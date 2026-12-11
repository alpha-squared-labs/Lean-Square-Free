/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneDoubleCoverProjection
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchLinearModel
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchLinearModel
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Quartic.PlaneQuarticPencil
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Coordinate lines and homogeneous restriction of the quadratic pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "Ternary" => MvPolynomial (Fin 3) ℂ
local notation "Binary" => MvPolynomial (Fin 2) ℂ

/-- The five coordinate lines in any of the retained bases of the left
plane have nonproportional equations, and no three of them meet. -/
theorem planeDoubleCoverLineForms {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5) :
    ∃ A : Matrix (Fin 5) (Fin 3) ℂ,
      let a := planeCoordinateForm A
      (∀ i, aeval (D.a ∘ I) (a i) = D.a i) ∧
      (∀ J : Fin 3 ↪ Fin 5, IsUnit (A.submatrix J id)) ∧
      (∀ i, (a i).IsHomogeneous 1 ∧ Prime (a i)) ∧
      (Pairwise fun i j => ¬a i ∣ a j) ∧
      ∀ x : Fin 3 → ℂ, x ≠ 0 →
        ∃ i j : Fin 5, i<j ∧ ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0 := by
  classical
  obtain ⟨rank,spanEq⟩ := planeDoubleCoverLeftSpan D full plane
  have expr (i : Fin 5) : ∃ c : Fin 3 → ℂ, ∑ j, c j • D.a (I j) = D.a i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := D.a ∘ I)).mp
    rw [spanEq I]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose c hc using expr
  let A := Matrix.of c
  let a := planeCoordinateForm A
  have ev (i : Fin 5) : aeval (D.a ∘ I) (a i) = D.a i := by
    simpa [a,planeCoordinateForm,A,Algebra.smul_def,Function.comp_def] using hc i
  have units (J : Fin 3 ↪ Fin 5) : IsUnit (A.submatrix J id) := by
    let S := univ.map J
    let f (j : Fin 3) : S := ⟨J j,mem_map_of_mem _ (mem_univ j)⟩
    have cols := ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).2 S (by simp [S,rank])).comp f
      (fun _ _ h => J.injective (congrArg Subtype.val h))
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    let g := Fintype.linearCombination ℂ (D.a ∘ I)
    apply LinearIndependent.of_comp g
    change LinearIndependent ℂ (fun j => g (A (J j)))
    have evalRow (i : Fin 5) : g (A i) = D.a i := hc i
    simpa only [evalRow] using (show LinearIndependent ℂ (fun j => D.a (J j)) from cols)
  refine ⟨A,ev,units,fun i => ?_,generalPosition A units⟩
  have hom : (a i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)
  have nz : a i ≠ 0 := fun h => (D.unitCoords i).1 (by rw [←ev,h,map_zero])
  refine ⟨hom,(irreducible_of_totalDegree_eq_one (hom.totalDegree nz) ?_).prime⟩
  intro s hs
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero nz
  exact isUnit_iff_ne_zero.mpr (fun h => hm (zero_dvd_iff.mp (h ▸ hs m)))

/-- The trace and norm divisibilities on the five coordinate lines give
four distinct fourth-power factors in the binary leading form on one line. -/
theorem planeCoverHomogeneousLeadingDegree (a : Fin 5 → Ternary) (θ : Fin 5 → ℂ)
    (roots : Function.Injective θ) (A B D : Ternary)
    (primitive : ∀ f : Ternary, f ∣ A → f ∣ B → f ∣ D → IsUnit f)
    (linear : ∀ i, (a i).IsHomogeneous 1) (prime : ∀ i, Prime (a i))
    (separate : Pairwise fun i j => ¬a i ∣ a j)
    (position : ∀ x : Fin 3 → ℂ, x ≠ 0 →
      ∃ i j : Fin 5, i<j ∧ ∀ t, t ≠ i → t ≠ j → eval x (a t) ≠ 0)
    (traceDiv : a 0^2 ∣ B+2*C (θ 0)*A)
    (normDiv : ∀ i, a i^4 ∣ A*C (θ i)^2+B*C (θ i)+D) :
    16 ≤ A.totalDegree := by
  classical
  obtain ⟨φ,hφ⟩ := planeFiveLineRestrictions a linear prime separate position
  let f := φ 0
  obtain ⟨ker,bound,degree,coprime⟩ := hφ 0
  have kill : f (a 0) = 0 := (ker _).mpr dvd_rfl
  have trace : f B+2*C (θ 0)*f A = 0 := by
    have hd := _root_.map_dvd f.toRingHom traceDiv
    change f (a 0^2) ∣ f (B+2*C (θ 0)*A) at hd
    simpa only [map_pow,map_add,map_mul,map_ofNat,algHom_C,MvPolynomial.algebraMap_eq,kill,
      zero_pow (by decide : (2:ℕ)≠0),zero_dvd_iff] using hd
  have norm (i : Fin 5) : (f (a i))^4 ∣ f A*C (θ i)^2+f B*C (θ i)+f D := by
    have hd := _root_.map_dvd f.toRingHom (normDiv i)
    change f (a i^4) ∣ f (A*C (θ i)^2+B*C (θ i)+D) at hd
    simpa only [map_pow,map_add,map_mul,algHom_C,MvPolynomial.algebraMap_eq] using hd
  have norm₀ : f A*C (θ 0)^2+f B*C (θ 0)+f D = 0 := by
    simpa only [kill,zero_pow (by decide : (4:ℕ)≠0),zero_dvd_iff] using norm 0
  have live : f A ≠ 0 := by
    intro ha
    have hb : f B = 0 := by simpa [ha] using trace
    have hd : f D = 0 := by simpa [ha,hb] using norm₀
    exact (prime 0).not_isUnit (primitive (a 0) ((ker _).mp ha) ((ker _).mp hb) ((ker _).mp hd))
  have divisors (i : Fin 5) (ne : i ≠ 0) : (f (a i))^4 ∣ f A := by
    have eqn : f A*C (θ i)^2 + f B*C (θ i) + f D = C (θ i-θ 0)^2*f A := by
      rw [map_sub]
      linear_combination norm₀ + (C (θ i)-C (θ 0))*trace
    have hd := norm i
    rw [eqn] at hd
    have unit : IsUnit (C (θ i-θ 0) : Binary) := (sub_ne_zero.mpr (roots.ne ne)).isUnit.map C
    exact (unit.pow 2).dvd_mul_left.mp hd
  let S : Finset (Fin 5) := (univ : Finset (Fin 5)).erase 0
  let G : Binary := ∏ i ∈ S, f (a i)
  have dvd : G^4 ∣ f A := by
    rw [show G^4 = ∏ i ∈ S, (f (a i))^4 from (prod_pow ..).symm]
    apply prod_dvd_of_isRelPrime
    · intro i hi j hj ne
      exact (coprime i j (ne_of_mem_erase hi) (ne_of_mem_erase hj) ne).pow_left.pow_right
    · intro i hi
      exact divisors i (ne_of_mem_erase hi)
  have nonzero (i : Fin 5) (hi : i ∈ S) : f (a i) ≠ 0 :=
    fun h => separate (ne_of_mem_erase hi).symm ((ker _).mp h)
  have gLive : G ≠ 0 := prod_ne_zero_iff.mpr nonzero
  have gd : G.totalDegree = 4 := by
    rw [show G = ∏ i ∈ S, f (a i) from rfl,prodDegree _ _ nonzero]
    calc
      _ = ∑ _ ∈ S, 1 := sum_congr rfl (fun i hi => degree i (ne_of_mem_erase hi))
      _ = 4 := by simp [S]
  have powDegree (n : ℕ) : (G^n).totalDegree = n*4 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ gLive) gLive,ih,gd,Nat.succ_mul]
  have out := (totalDegree_le_of_dvd_of_isDomain dvd live).trans (bound A)
  simpa only [powDegree] using out

/-- A nonconstant affine linear equation loses none of its powers when
divisibility in a pivot chart is lifted to a homogeneous form. -/
theorem planeCoverDehomogenizedPowerContraction (p : Fin 3) {a F : Ternary}
    (linear : a.IsHomogeneous 1) (nonconstant : (TauCeti.dehomogenize p a).totalDegree = 1)
    {g m : ℕ} (hom : F.IsHomogeneous g)
    (dvd : (TauCeti.dehomogenize p a)^m ∣ TauCeti.dehomogenize p F) : a^m ∣ F := by
  let f := TauCeti.dehomogenize (R := ℂ) p
  have nz : f a ≠ 0 := by
    intro h
    change (f a).totalDegree = 1 at nonconstant
    simp [h] at nonconstant
  have degree (k : ℕ) : ((f a)^k).totalDegree = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ nz) nz,ih,nonconstant]
  obtain ⟨q,hq⟩ := dvd
  change f F = (f a)^m*q at hq
  by_cases z : q = 0
  · have ev : f F = f 0 := by rw [hq,z,mul_zero,map_zero]
    have zero : F = 0 := TauCeti.dehomogenize_injOn p g hom (isHomogeneous_zero _ _ _) ev
    simpa only [zero] using (dvd_zero (a^m))
  have bound := (TauCeti.totalDegree_dehomogenize_le p F).trans hom.totalDegree_le
  change (f F).totalDegree ≤ g at bound
  rw [hq,totalDegree_mul_of_isDomain (pow_ne_zero _ nz) z,degree] at bound
  obtain ⟨Q,hQ,eqn⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq p (p := q)
    (show q.totalDegree ≤ g-m by omega)
  have hg : (a^m*Q).IsHomogeneous g := by
    simpa only [one_mul,Nat.add_sub_of_le (show m ≤ g by omega)] using (linear.pow m).mul hQ
  refine ⟨Q,TauCeti.dehomogenize_injOn p g hom hg ?_⟩
  change f F = f (a^m*Q)
  rw [hq,map_mul,map_pow,eqn]

end
end SquareFreeQuintic
