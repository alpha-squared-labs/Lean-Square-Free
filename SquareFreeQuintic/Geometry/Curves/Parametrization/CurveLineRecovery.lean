/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveLineDirections

/-! Rational recovery of the incidence input on a line projection. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset Submodule IntermediateField
noncomputable section

/-- The reciprocal squares of the five actual coordinates have independent
coefficients on a line. Clearing the product and evaluating at each affine
root isolates its coefficient. The remaining coordinate is constant one. -/
theorem curveLineReciprocalSquares {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.a)=1) (line : Module.finrank ℂ (span ℂ (Set.range D.a))=2)
    (c : Fin 5 → ℂ) (nz : c≠0) : ∑ i,algebraMap ℂ K (c i)/D.a i^2≠0 := by
  classical
  obtain ⟨tr,p,_,ev,_,_,roots⟩ := curveLineDirections D dim line
  let R (i) := ∏ j∈univ.erase i,p j
  let G := ∑ i, C (c i)*R i^2
  intro van
  have total := congrArg (fun y => (∏ j,D.a j)^2*y) van
  rw [mul_zero,mul_sum] at total
  have zero : G=0 := by
    apply transcendental_iff_injective.mp tr
    rw [map_zero]
    change aeval (D.a 1) (∑ i,C (c i)*R i^2)=_
    simp only [R,map_sum,map_mul,map_pow,map_prod,aeval_C,ev]
    convert total using 1
    apply sum_congr rfl
    intro i _
    rw [←mul_prod_erase univ D.a (mem_univ i)]
    field_simp [(D.unitCoords i).1]
  have off (i : Fin 5) (ni : i≠0) : c i=0 := by
    obtain ⟨z,hit,other⟩ := roots i ni
    have value := congrArg (eval z) zero
    simp only [G,eval_finsetSum,eval_mul,eval_C,eval_pow,R,eval_prod,eval_zero] at value
    rw [sum_eq_single i] at value
    · exact (mul_eq_zero.mp value).resolve_right (pow_ne_zero _ (prod_ne_zero_iff.mpr (fun j hj => other j (ne_of_mem_erase hj))))
    · intro j _ ji
      have zeroProd : ∏ k∈univ.erase j,(p k).eval z=0 :=
        prod_eq_zero (mem_erase_of_ne_of_mem ji.symm (mem_univ i)) hit
      simp [zeroProd]
    · simp
  apply nz
  funext i
  by_cases ind : i=0
  · subst i
    rw [sum_eq_single 0] at van
    · change c 0=0
      simpa only [D.normalized.1,one_pow,div_one,map_eq_zero] using van
    · intro j _ ne; simp [off j ne]
    · simp
  · exact off i ind

/-- A nontrivial linear relation on the cofactor coordinates recovers n
and every cofactor coordinate in the field of the actual left line. -/
theorem curveLineRelationField {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.a)=1) (line : Module.finrank ℂ (span ℂ (Set.range D.a))=2)
    (c : Fin 5 → ℂ) (nz : c≠0) (rel : ∑ i,c i • D.b i=0) :
    D.n=(∑ i,algebraMap ℂ K (D.θ i)*(algebraMap ℂ K (c i)/D.a i^2)) /
      (∑ i,algebraMap ℂ K (c i)/D.a i^2) ∧ blockField D.a=⊤ := by
  let φ := algebraMap ℂ K
  let h (i) := φ (c i)/D.a i^2
  let q := D.n-φ (D.θ 0)
  have den := curveLineReciprocalSquares D dim line c nz
  have identity (i) : q*(c i • D.b i)=(D.n-φ (D.θ i))*h i := by
    rw [Algebra.smul_def]
    change (D.n-φ (D.θ 0))*(φ (c i)*D.b i)=(D.n-φ (D.θ i))*(φ (c i)/D.a i^2)
    have inc := D.incidence i
    dsimp only [φ]
    field_simp [(D.unitCoords i).1]
    linear_combination algebraMap ℂ K (c i) * inc
  have s := congrArg (q*·) rel
  rw [mul_zero,mul_sum] at s
  simp only [identity,sub_mul,sum_sub_distrib,←mul_sum] at s
  have formula := (eq_div_iff den).mpr (sub_eq_zero.mp s)
  refine ⟨formula,?_⟩
  let E := blockField D.a
  have am (i) : D.a i∈E := subset_adjoin ℂ _ (Set.mem_range_self i)
  have hm (i) : h i∈E := E.div_mem (E.algebraMap_mem _) (_root_.pow_mem (am i) 2)
  have nm : D.n∈E := formula ▸ E.div_mem (E.sum_mem (fun i _ => E.mul_mem (E.algebraMap_mem _) (hm i)))
    (E.sum_mem (fun i _ => hm i))
  have live : q≠0 := by
    intro zero
    have a := D.incidence 1
    change q*D.a 1^2*D.b 1=D.n-φ (D.θ 1) at a
    rw [zero,zero_mul,zero_mul] at a
    have equal : φ (D.θ 0)=φ (D.θ 1) := (sub_eq_zero.mp zero).symm.trans (sub_eq_zero.mp a.symm)
    exact (by decide : (0:Fin 5)≠1) (D.distinct (φ.injective equal))
  apply top_unique
  rw [←D.generated,adjoin_le_iff]
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact am i
  · have val : D.b i=(D.n-φ (D.θ i))/(q*D.a i^2) :=
      (eq_div_iff (mul_ne_zero live (pow_ne_zero _ (D.unitCoords i).1))).mpr ((mul_comm ..).trans (D.incidence i))
    exact val ▸ E.div_mem (E.sub_mem nm (E.algebraMap_mem _)) (E.mul_mem (E.sub_mem nm (E.algebraMap_mem _)) (_root_.pow_mem (am i) 2))

end
end SquareFreeQuintic
