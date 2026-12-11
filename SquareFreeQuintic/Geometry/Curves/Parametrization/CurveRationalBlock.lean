/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearImage
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveParameterInterpolation

/-! Primitive binary forms for the other projection over the degree-one curve parameter. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

/-- Clear all denominators by one polynomial and remove the common
polynomial factor. This also handles identically zero coordinate entries. -/
theorem curveRationalBlock (v : Fin 5 → RatFunc ℂ) (live : ∃ i,v i≠0) :
    ∃ (p : Fin 5 → ℂ[X]) (d : ℕ) (h : RatFunc ℂ),h≠0 ∧
      (∀ i,algebraMap ℂ[X] (RatFunc ℂ) (p i)=h*v i) ∧
      (∀ i,(p i).natDegree≤d) ∧ (∃ i,(p i).natDegree=d ∧ p i≠0) ∧
      (∀ i,((p i).homogenize d).IsHomogeneous d) ∧
      (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z ((p i).homogenize d)≠0) := by
  classical
  let φ := algebraMap ℂ[X] (RatFunc ℂ)
  let D := ∏ i,(v i).denom
  let A (i : Fin 5) := (∏ j∈univ.erase i,(v j).denom)*(v i).num
  have dpos : D≠0 := prod_ne_zero_iff.mpr fun i _ => (v i).denom_ne_zero
  have orig (i) : φ (A i)=φ D*v i := by
    have frac := (eq_div_iff (RatFunc.algebraMap_ne_zero (v i).denom_ne_zero)).mp (v i).num_div_denom.symm
    dsimp only [D,A]
    rw [←prod_erase_mul _ _ (mem_univ i),map_mul,map_mul,←frac]
    ring
  obtain ⟨o,no⟩ := live
  have ao : A o≠0 := by
    intro zero
    exact (mul_ne_zero (RatFunc.algebraMap_ne_zero dpos) no) (by rw [←orig,zero,map_zero])
  obtain ⟨p,divide,gcd⟩ := univ.extract_gcd A (univ_nonempty : (univ : Finset (Fin 5)).Nonempty)
  let g := univ.gcd A
  have gnz : g≠0 := fun h => ao ((divide o (mem_univ o)).trans (by rw [show univ.gcd A=0 from h,zero_mul]))
  have pnz : p o≠0 := fun h => ao (by rw [divide o (mem_univ o),h,mul_zero])
  have scale (i) : φ (p i)=(φ D/φ g)*v i := by
    have row := orig i
    rw [divide i (mem_univ i),map_mul] at row
    field_simp [show φ g≠0 from RatFunc.algebraMap_ne_zero gnz]
    linear_combination row
  let d := univ.sup (fun i => (p i).natDegree)
  have deg (i) : (p i).natDegree≤d := le_sup (f := fun i => (p i).natDegree) (mem_univ i)
  have full : ∃ i,(p i).natDegree=d ∧ p i≠0 := by
    by_cases zero : d=0
    · exact ⟨o,le_antisymm (deg o) (zero ▸ Nat.zero_le _),pnz⟩
    obtain ⟨i,_,hit⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (p i).natDegree)
    exact ⟨i,hit.symm,fun z => zero (by exact hit.trans (by rw [z,natDegree_zero]))⟩
  obtain ⟨b,bez⟩ := univ.gcd_eq_sum_mul p
  have free (x : ℂ) : ∃ i,(p i).eval x≠0 := by
    by_contra! fail
    rw [gcd] at bez
    have eqn := congrArg (Polynomial.eval x) bez
    simp only [eval_one,eval_finsetSum,eval_mul,fail,zero_mul,sum_const_zero] at eqn
    exact one_ne_zero eqn
  refine ⟨p,d,_,div_ne_zero (RatFunc.algebraMap_ne_zero dpos) (RatFunc.algebraMap_ne_zero gnz),
    scale,deg,full,fun i => isHomogeneous_homogenize _,?_⟩
  intro z nz
  by_cases zero : z 1=0
  · have nonzero : z 0≠0 := fun h => nz (funext fun i => by fin_cases i <;> assumption)
    obtain ⟨i,full,pi⟩ := full
    refine ⟨i,?_⟩
    change MvPolynomial.aeval z _≠0
    rw [aeval_homogenize_of_eq_zero _ _ _ zero,Algebra.algebraMap_self_apply,←full]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr pi) (pow_ne_zero _ nonzero)
  · obtain ⟨i,hit⟩ := free (z 0/z 1)
    refine ⟨i,?_⟩
    change MvPolynomial.aeval z _≠0
    rw [aeval_homogenize (deg i) z zero]
    exact mul_ne_zero hit (pow_ne_zero _ zero)

end
end SquareFreeQuintic
