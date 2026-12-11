/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic

/-! The two systems of coordinates on the diagonal surface. Coordinates
on both parameter lines are homogeneous, including at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- Clear the five denominators in the coordinate ratios vᵢ/zᵢ. -/
def surfaceClearedRatios {R : Type*} [CommRing R] (v z : Fin 5 → R) (i : Fin 5) : R :=
  v i * ∏ j ∈ Finset.univ.erase i, z j

private theorem clearedZero {k : Type*} [Field k] (v z : Fin 5 → k)
    (vh : ∃ s, v s ≠ 0) (zh : ∀ i j, z i = 0 → z j = 0 → i = j) :
    (∀ i, surfaceClearedRatios v z i = 0) ↔ ∃ i, v i = 0 ∧ z i = 0 := by
  classical
  constructor
  · intro zero
    obtain ⟨i,hi⟩ : ∃ i, z i = 0 := by
      by_contra! nz
      obtain ⟨s,hs⟩ := vh
      exact (mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j))) (zero s)
    have unit : ∏ j ∈ Finset.univ.erase i, z j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj he => (Finset.mem_erase.mp hj).1 (zh j i he hi))
    exact ⟨i,(mul_eq_zero.mp (zero i)).resolve_right unit,hi⟩
  · rintro ⟨i,hv,hz⟩ j
    by_cases eqn : i = j
    · subst j; simp [surfaceClearedRatios,hv]
    · have prod := Finset.prod_eq_zero (f := z) (Finset.mem_erase_of_ne_of_mem eqn (Finset.mem_univ i)) hz
      simp [surfaceClearedRatios,prod]

/-- With qᵢ = N−θᵢL and uᵢ a pencil of pairwise independent binary forms,
both systems have precisely the five common parameter points. The second
equivalence also rules out extra base points of the b-system. -/
theorem diagonalSurfaceBasePoints {k : Type*} [Field k] (θ a b : Fin 5 → k)
    (hθ : Function.Injective θ) (hab : ∀ i j, i ≠ j → a i*b j - a j*b i ≠ 0)
    (N L U V : k) (hn : N ≠ 0 ∨ L ≠ 0) (hu : U ≠ 0 ∨ V ≠ 0) :
    let q i := N-θ i*L
    let u i := a i*U+b i*V
    ((∀ i, surfaceClearedRatios q u i = 0) ↔ ∃ i, q i = 0 ∧ u i = 0) ∧
      ((∀ i, surfaceClearedRatios (fun i => u i^2) q i = 0) ↔ ∃ i, q i = 0 ∧ u i = 0) := by
  intro q u
  have distinctQ (i j : Fin 5) (hi : q i = 0) (hj : q j = 0) : i = j := by
    have nz : L ≠ 0 := by
      rintro rfl
      exact hn.elim (fun n => n (by simpa [q] using hi)) (fun l => l rfl)
    apply hθ
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right nz
    dsimp only [q] at hi hj
    linear_combination hj-hi
  have distinctU (i j : Fin 5) (hi : u i = 0) (hj : u j = 0) : i = j := by
    by_contra ne
    have det := hab i j ne
    dsimp only [u] at hi hj
    rcases hu with hn | hn
    · exact (mul_ne_zero det hn) (by linear_combination b j*hi-b i*hj)
    · exact (mul_ne_zero det hn) (by linear_combination a i*hj-a j*hi)
  have live (g : Fin 5 → k) (sep : ∀ i j, g i = 0 → g j = 0 → i = j) : ∃ i, g i ≠ 0 := by
    by_contra! zero
    exact (by decide : (0 : Fin 5) ≠ 1) (sep 0 1 (zero _) (zero _))
  obtain ⟨i,hui⟩ := live u distinctU
  refine ⟨clearedZero q u (live q distinctQ) distinctU,?_⟩
  rw [clearedZero _ _ ⟨i,pow_ne_zero 2 hui⟩ distinctQ]
  simp [and_comm]

private theorem clearedIdeal {R : Type*} [CommRing R] (v z : Fin 5 → R) (i : Fin 5)
    (units : ∀ j ≠ i, IsUnit (v j) ∧ IsUnit (z j)) :
    Ideal.span (Set.range (surfaceClearedRatios v z)) = Ideal.span {v i,z i} := by
  classical
  let T := Finset.univ.erase i
  have uz : IsUnit (∏ j ∈ T, z j) := IsUnit.prod_iff.mpr (fun j hj => (units j (Finset.mem_erase.mp hj).1).2)
  have self : Ideal.span {surfaceClearedRatios v z i} = Ideal.span {v i} :=
    Ideal.span_singleton_mul_right_unit uz _
  have away (j : Fin 5) (ne : j ≠ i) :
      Ideal.span {surfaceClearedRatios v z j} = Ideal.span {z i} := by
    let S := Finset.univ.erase j
    have mem : i ∈ S := Finset.mem_erase_of_ne_of_mem ne.symm (Finset.mem_univ _)
    have prod := Finset.mul_prod_erase S z mem
    have rest : IsUnit (v j * ∏ s ∈ S.erase i, z s) :=
      (units j ne).1.mul (IsUnit.prod_iff.mpr (fun s hs => (units s (Finset.mem_erase.mp hs).1).2))
    change Ideal.span {v j * ∏ s ∈ S, z s} = _
    rw [← prod,mul_left_comm]
    exact Ideal.span_singleton_mul_right_unit rest _
  rw [Ideal.span_insert]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro g ⟨j,rfl⟩
    have mem := Ideal.subset_span (Set.mem_singleton (surfaceClearedRatios v z j))
    by_cases hj : j = i
    · subst j; rw [self] at mem; exact Ideal.mem_sup_left mem
    · rw [away j hj] at mem; exact Ideal.mem_sup_right mem
  · obtain ⟨j,ne⟩ : ∃ j : Fin 5, j ≠ i := exists_ne i
    have each (s) : Ideal.span {surfaceClearedRatios v z s} ≤ Ideal.span (Set.range (surfaceClearedRatios v z)) :=
      Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨s,rfl⟩)
    exact sup_le (self ▸ each i) (away j ne ▸ each j)

/-- At the ith base point the other four q- and u-factors are units.
The two base ideals are exactly (qᵢ,uᵢ) and (qᵢ,uᵢ²). -/
theorem diagonalSurfaceBaseIdeals {R : Type*} [CommRing R] (q u : Fin 5 → R) (i : Fin 5)
    (units : ∀ j ≠ i, IsUnit (q j) ∧ IsUnit (u j)) :
    Ideal.span (Set.range (surfaceClearedRatios q u)) = Ideal.span {q i,u i} ∧
      Ideal.span (Set.range (surfaceClearedRatios (fun j => u j^2) q)) = Ideal.span {q i,u i^2} := by
  refine ⟨clearedIdeal q u i units,?_⟩
  rw [clearedIdeal _ _ i (fun j hj => ⟨(units j hj).2.pow 2,(units j hj).1⟩),Ideal.span_pair_comm]

/-- Each pair qᵢ = uᵢ = 0 gives a single projective parameter point,
with representatives [θᵢ:1] and [−bᵢ:aᵢ]. This includes a zero of uᵢ
at infinity when aᵢ = 0. -/
theorem diagonalSurfaceBaseRepresentatives {k : Type*} [Field k] (θ a b N L U V : k)
    (form : a ≠ 0 ∨ b ≠ 0) (hn : N ≠ 0 ∨ L ≠ 0) (hu : U ≠ 0 ∨ V ≠ 0) :
    (N-θ*L = 0 ∧ a*U+b*V = 0) ↔
      ∃ s t : k, s ≠ 0 ∧ t ≠ 0 ∧ N = s*θ ∧ L = s ∧ U = t*(-b) ∧ V = t*a := by
  constructor
  · rintro ⟨qe,ue⟩
    have ln : L ≠ 0 := by rintro rfl; exact hn.elim (fun n => n (by simpa using qe)) (fun l => l rfl)
    have nval : N = L*θ := by linear_combination qe
    by_cases az : a = 0
    · have bn := form.resolve_left (not_not.mpr az)
      have vz : V = 0 := (mul_eq_zero.mp (by simpa [az] using ue : b*V = 0)).resolve_left bn
      have un := hu.resolve_right (not_not.mpr vz)
      refine ⟨L,-U/b,ln,div_ne_zero (neg_ne_zero.mpr un) bn,nval,rfl,?_,?_⟩
      · field_simp
      · simp [az,vz]
    · have vn : V ≠ 0 := by
        rintro rfl
        have un : U = 0 := (mul_eq_zero.mp (by simpa using ue : a*U = 0)).resolve_left az
        exact hu.elim (fun h => h un) (fun h => h rfl)
      refine ⟨L,V/a,ln,div_ne_zero vn az,nval,rfl,?_,(div_mul_cancel₀ V az).symm⟩
      field_simp [az]
      linear_combination ue
  · rintro ⟨s,t,_,_,rfl,rfl,rfl,rfl⟩
    constructor <;> ring

/-- Pull back the two base ideals to both affine charts of the first
blowup. In u = s v both residual systems are base-point free. In s = u z,
the second has residual ideal (z,u), the origin of that chart. -/
theorem diagonalSurfaceBlowupCharts {R : Type*} [CommRing R] (s v : R) :
    Ideal.span {s,s*v} = Ideal.span {s} ∧
    Ideal.span {s,(s*v)^2} = Ideal.span {s} ∧
    Ideal.span {s*v,s} = Ideal.span {s} ∧
    Ideal.span {s*v,s^2} = Ideal.span {s}*Ideal.span {v,s} := by
  refine ⟨Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_right ..),
    Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨s*v^2,by ring⟩,
    Ideal.span_pair_eq_span_right_iff_dvd.mpr (dvd_mul_right ..),?_⟩
  rw [Ideal.span_insert v {s},Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,← pow_two,Ideal.span_insert]

/-- Three consecutive members of the cyclic diagonal system determine
all five product coordinates as linear forms in the first two. -/
theorem diagonalSurfaceLinearForms {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (u : Fin 5 → W) (a b c : Fin 5 → k) (lead : ∀ i, c i ≠ 0)
    (relations : ∀ i, a i • u i + b i • u (i+1) + c i • u (i+2) = 0) :
    ∃ A B : Fin 5 → k, ∀ i, u i = A i • u 0 + B i • u 1 := by
  let S := Submodule.span k ({u 0,u 1} : Set W)
  have next (i : Fin 5) (h : u i ∈ S) (h' : u (i+1) ∈ S) : u (i+2) ∈ S := by
    have eqn : c i • u (i+2) = -(a i • u i + b i • u (i+1)) := eq_neg_of_add_eq_zero_right (relations i)
    have inside := S.smul_mem (c i)⁻¹ (eqn ▸ S.neg_mem (S.add_mem (S.smul_mem _ h) (S.smul_mem _ h')))
    simpa only [smul_smul,inv_mul_cancel₀ (lead i),one_smul] using inside
  have zero : u 0 ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have one : u 1 ∈ S := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have two : u 2 ∈ S := next 0 zero one
  have three : u 3 ∈ S := next 1 one two
  have four : u 4 ∈ S := next 2 two three
  have all (i : Fin 5) : u i ∈ S := by fin_cases i <;> assumption
  choose A B h using fun i => Submodule.mem_span_pair.mp (all i)
  exact ⟨A,B,fun i => (h i).symm⟩

/-- Pairwise nonproportional product coordinates give distinct roots of
the five binary forms. The proof also covers a form proportional to V. -/
theorem diagonalSurfaceDistinctForms {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (u : Fin 5 → W) (U V : W) (A B : Fin 5 → k) (forms : ∀ i, u i = A i • U + B i • V)
    (nonzero : ∀ i, u i ≠ 0) (distinct : ∀ i j, i ≠ j → ∀ c : k, u i ≠ c • u j) :
    ∀ i j, i ≠ j → A i*B j-A j*B i ≠ 0 := by
  intro i j ne det
  have line (c : k) (a : A i = c*A j) (b : B i = c*B j) : False := by
    apply distinct i j ne c
    rw [forms i,forms j,smul_add,smul_smul,smul_smul,← a,← b]
  by_cases nz : A j ≠ 0
  · apply line (A i/A j) (div_mul_cancel₀ _ nz).symm
    field_simp [nz]
    linear_combination -det
  · have aj := not_ne_iff.mp nz
    have bj : B j ≠ 0 := fun h => nonzero j (by simp [forms j,aj,h])
    apply line (B i/B j) _ (div_mul_cancel₀ _ bj).symm
    field_simp [bj]
    linear_combination det

end
end SquareFreeQuintic
