/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencilModel
import TauCeti.RingTheory.MvPolynomial.Finrank
import SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration

/-! The left image at the unit endpoint is a linear plane,
using the same mixed Hilbert function as the branch. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Submodule Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private abbrev Piece (r n : ℕ) := restrictTotalDegree (Fin r) ℂ n
private abbrev Values {r : ℕ} (y : Fin r → K) (n : ℕ) :=
  (Piece r n).map (aeval (R := ℂ) y).toLinearMap

private theorem valuesInPower {r : ℕ} (y : Fin r → K) (V : Submodule ℂ K)
    (one : 1 ≤ V) (inside : ∀ i, y i ∈ V) (n : ℕ) : Values y n ≤ V^n := by
  rintro _ ⟨p,mem,rfl⟩
  change aeval y p ∈ _
  have bound := (mem_restrictTotalDegree _ _ _).mp mem
  rw [p.as_sum,map_sum]
  apply sum_mem
  intro m hm
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),← Algebra.smul_def]
  apply Submodule.smul_mem
  have le := (MvPolynomial.le_totalDegree hm).trans bound
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at le
  exact pow_right_monotone one le (coordinateProductMemPower V univ _ (fun i => m i)
    (fun i _ => V.pow_mem_pow (inside i) _))

/-- A nonlinear principal equation in a three-coordinate affine projection
forces at least (n+1)² independent sections of degree at most n for n ≥ 2. -/
private theorem nonlinearValues (y : Fin 3 → K) (Q : MvPolynomial (Fin 3) ℂ) (nz : Q ≠ 0)
    (deg : 2 ≤ Q.totalDegree) (kernel : ∀ p, aeval y p=0 → Q∣p) (m : ℕ) :
    (m+3)^2 ≤ Module.finrank ℂ (Values y (m+2)) := by
  let U := Piece 3 (m+2)
  let e := (aeval (R := ℂ) y).toLinearMap.comp U.subtype
  have rk := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at rk
  have le : e.ker.map U.subtype ≤ (Piece 3 m).map (LinearMap.mulLeft ℂ Q) := by
    rintro _ ⟨p,mem,rfl⟩
    obtain ⟨h,eqn⟩ := kernel p.val (LinearMap.mem_ker.mp mem)
    by_cases zero : h=0
    · exact ⟨0,zero_mem _,by simp [eqn,zero]⟩
    have d := (mem_restrictTotalDegree _ _ _).mp p.property
    rw [eqn,totalDegree_mul_of_isDomain nz zero] at d
    exact ⟨h,(mem_restrictTotalDegree _ _ _).mpr (by omega),eqn.symm⟩
  have dim := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le ..)
  rw [← (Submodule.equivMapOfInjective U.subtype U.injective_subtype e.ker).finrank_eq] at dim
  change Module.finrank ℂ (Values y (m+2)) + _ = Module.finrank ℂ (restrictTotalDegree (Fin 3) ℂ (m+2)) at rk
  rw [TauCeti.finrank_restrictTotalDegree,Fintype.card_fin] at rk
  change _ ≤ Module.finrank ℂ (restrictTotalDegree (Fin 3) ℂ m) at dim
  rw [TauCeti.finrank_restrictTotalDegree,Fintype.card_fin] at dim
  have count : (m+3)^2 + (m+3).choose 3 = (m+2+3).choose 3 := by
    rw [show m+2+3=(m+3)+1+1 by omega,Nat.choose_succ_succ' (m+3+1) 2,
      Nat.choose_succ_succ' (m+3) 2,Nat.choose_succ_succ' (m+3) 1,Nat.choose_one_right]
    have eqn := Nat.choose_succ_right_eq (m+3) 1
    simp only [Nat.choose_one_right] at eqn
    rw [show m+3-1=m+2 by omega] at eqn
    nlinarith
  change Module.finrank ℂ (Values y (m+2)) + _ = _ at rk
  omega

private theorem relationDegree (D : Branch K) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (unit : d 0=1) (y : Fin 3 → K) (coords : ∀ i,y i ∈ span ℂ (Set.range D.a))
    (Q : MvPolynomial (Fin 3) ℂ) (nz : Q ≠ 0) (kernel : ∀ p, aeval y p=0 → Q∣p) :
    Q.totalDegree ≤ 1 := by
  by_contra! nonlinear
  let U := span ℂ (Set.range D.a)
  have one : 1 ≤ U := Submodule.one_le.mpr (D.normalized.1 ▸ subset_span (Set.mem_range_self 0))
  have lower (n : ℕ) (large : 2 ≤ n) (k : ℕ) : n^2 ≤ biHilbert D.a D.b n k := by
    have bound := nonlinearValues y Q nz nonlinear kernel (n-2)
    rw [Nat.sub_add_cancel large,show n-2+3=n+1 by omega] at bound
    have finite : Module.Finite ℂ (U^n : Submodule ℂ K) := Module.Finite.of_fg
      ((Submodule.fg_span (Set.finite_range D.a)).pow n)
    have pure : Module.finrank ℂ (U^n : Submodule ℂ K) = biHilbert D.a D.b n 0 := by
      rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
    exact (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans (bound.trans
      ((Submodule.finrank_mono (valuesInPower y U one coords n)).trans (pure ▸ branchBiHilbertMono D le_rfl (Nat.zero_le k))))
  let A := 2*d 1 + d 2 + 1
  have ap : 0 < A := by dsimp [A]; omega
  have limit := mixed A 1 ap one_pos
  simp only [Nat.cast_one,one_mul] at limit
  have volume : 2*(A:ℝ)^2 ≤ mixedVolume 2 d A 1 := by
    apply ge_of_tendsto limit
    filter_upwards [eventually_ge_atTop 2] with k hk
    have bound := lower (k*A) (by nlinarith only [ap,hk,Nat.mul_le_mul_left k ap]) k
    have kr : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    rw [Nat.mul_comm A k]
    norm_num [Nat.factorial] at ⊢
    apply (le_div_iff₀ (sq_pos_of_pos kr)).mpr
    have bd : ((k:ℝ)*A)^2 ≤ biHilbert D.a D.b (k*A) k := by exact_mod_cast bound
    nlinarith only [bd]
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,unit] at volume
  have h : A^2 ≤ 2*d 1*A+d 2 := by
    exact_mod_cast (by nlinarith only [volume] : (A:ℝ)^2 ≤ 2*d 1*A+d 2)
  have rest : d 2 ≤ d 2 * A := by simpa using Nat.mul_le_mul_left (d 2) ap
  dsimp only [A] at h rest
  nlinarith only [h,rest]

/-- First sentence. H² = 1 forces the five left coordinates of
the original generic point to span dimension three over ℂ. -/
theorem planeBranchLinearRank (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) :
    Module.finrank ℂ (span ℂ (Set.range D.a)) = 3 := by
  classical
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let y (i : Fin 2) := D.a (I i.succ)
  have zero : D.a (I 0) = 1 := D.normalized.1
  have gen : IntermediateField.adjoin ℂ (Set.range y) = ⊤ := by
    simpa only [zero,div_one,y] using planeBranchDirectionField D full mixed unit I
  have fieldAlg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range y)) K := by
    rw [gen]; infer_instance
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp fieldAlg
  have ind : AlgebraicIndependent ℂ y :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ y (by simp [full.1])).1
  let W := Values y 1
  let S := span ℂ (Set.range D.a)
  have wdim : Module.finrank ℂ W = 3 := by
    change Module.finrank ℂ ((Piece 2 1).map (aeval (R := ℂ) y).toLinearMap) = 3
    rw [← (Submodule.equivMapOfInjective (aeval (R := ℂ) y).toLinearMap ind (Piece 2 1)).finrank_eq,
      TauCeti.finrank_restrictTotalDegree,Fintype.card_fin]
    decide
  have one : 1 ≤ S := Submodule.one_le.mpr (D.normalized.1 ▸ subset_span (Set.mem_range_self 0))
  have ys (i) : y i ∈ S := subset_span (Set.mem_range_self _)
  have inside : W ≤ S := by simpa using valuesInPower y S one ys 1
  have all (i : Fin 5) : D.a i ∈ W := by
    let z : Fin 3 → K := Fin.cases (D.a i) y
    have dep : ¬ AlgebraicIndependent ℂ z := by
      intro hi
      have lt := hi.lift_cardinalMk_le_trdeg
      simp [full.1] at lt
      exact (by decide : ¬(3:ℕ) ≤ 2) (by exact_mod_cast lt)
    obtain ⟨Q,ir,_,ker⟩ := exists_principal_relation_of_dependent (D.a i) y ind dep
    have coords (j) : z j ∈ S := Fin.cases (subset_span (Set.mem_range_self i)) ys j
    have small := relationDegree D mixed unit z coords Q ir.ne_zero (fun p => (ker p).mp)
    let U := Piece 3 1
    let e := (aeval (R := ℂ) z).toLinearMap.comp U.subtype
    have proper : e.ker ≠ ⊥ := by
      intro empty
      have mem : (⟨Q,(mem_restrictTotalDegree _ _ _).mpr small⟩ : U) ∈ e.ker := (ker Q).mpr dvd_rfl
      rw [empty,Submodule.mem_bot] at mem
      exact ir.ne_zero (congrArg Subtype.val mem)
    have dim := e.finrank_range_add_finrank_ker
    have pos := Submodule.one_le_finrank_iff.mpr proper
    rw [LinearMap.range_comp,Submodule.range_subtype] at dim
    have udim : Module.finrank ℂ U=4 := by
      change Module.finrank ℂ (restrictTotalDegree (Fin 3) ℂ 1) = 4
      rw [TauCeti.finrank_restrictTotalDegree,Fintype.card_fin]; decide
    let T := Values z 1
    have sub : W ≤ T := by
      rintro _ ⟨p,hp,rfl⟩
      refine ⟨rename Fin.succ p,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_rename_le _ _).trans ((mem_restrictTotalDegree _ _ _).mp hp)),?_⟩
      exact aeval_rename _ z p
    have equal : W=T := Submodule.eq_of_le_of_finrank_le sub (by
      change Module.finrank ℂ T + _ = _ at dim
      omega)
    rw [equal]
    exact ⟨X 0,(mem_restrictTotalDegree _ _ _).mpr (by simp),aeval_X z 0⟩
  have same : S=W := le_antisymm (span_le.mpr (Set.range_subset_iff.mpr all)) inside
  change Module.finrank ℂ S = 3
  rw [same,wdim]

end
end SquareFreeQuintic
