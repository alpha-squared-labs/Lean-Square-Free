/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveResultantChoice

/-! A single nonzero integer of controlled height for all coordinate contents of a binary block. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

/-- From base-point-free integral binary forms, choose the bounded
combinations. Their resultant works simultaneously for every primitive
parameter. H bounds the d+1 binary coefficients (in the chart [X:1]). -/
theorem curveBlockContent (A : Fin 5 → MvPolynomial (Fin 2) ℤ) (d : ℕ) (hd : 0<d)
    (hom : ∀ i,(A i).IsHomogeneous d)
    (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,aeval z (A i)≠0)
    (H : ℝ) (nonneg : 0≤H)
    (height : ∀ i j, |((aeval ![Polynomial.X,1] (A i) : Polynomial ℤ).coeff j:ℝ)|≤H) :
    ∃ R : ℤ,R≠0 ∧ |(R:ℝ)|≤((d+d).factorial:ℝ)*(5*(1+4*(d:ℝ))^4*H)^(d+d) ∧
      ∀ (z : Fin 2 → ℤ),IsCoprime (z 0) (z 1) → ∀ g : ℤ,(∀ i,g∣eval z (A i)) → g∣R := by
  classical
  let p (i) := (aeval ![Polynomial.X,1] (A i) : Polynomial ℤ)
  have degree (i) : (p i).natDegree≤d := (hom i).natDegree_aeval_X_one_le
  have lift (i) : (p i).homogenize d=A i := Polynomial.homogenize_eq_of_isHomogeneous (hom i) rfl
  have inf : ∃ i,(p i).natDegree=d := by
    obtain ⟨i,hit⟩ := free ![1,0] (fun h => one_ne_zero (congrFun h 0))
    rw [←lift,Polynomial.aeval_homogenize_one_zero] at hit
    exact ⟨i,le_antisymm (degree i) (Polynomial.le_natDegree_of_ne_zero (fun h => hit (by rw [h,map_zero])))⟩
  have affine (z : ℂ) : ∃ i,Polynomial.aeval z (p i)≠0 := by
    obtain ⟨i,hit⟩ := free ![z,1] (fun h => one_ne_zero (congrFun h 1))
    rw [←lift,Polynomial.aeval_homogenize_of_eq_one (degree i) _ (by rfl)] at hit
    exact ⟨i,hit⟩
  obtain ⟨i,q,small,live⟩ := curveNonzeroResultant p d hd degree inf affine
  let Q := ∑ j : Fin 5,((q:ℤ)^j.val) • p j
  have qdeg : Q.natDegree≤d := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (Polynomial.natDegree_smul_le ..).trans (degree j))
  have identity : (A i).binaryResultant (Q.homogenize d) d d=(p i).resultant Q d d := by
    rw [←lift,Polynomial.binaryResultant_homogenize]
  let S : ℝ := 1+4*d
  have one : 1≤S := by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have sq : (q:ℝ)≤S := by dsimp [S]; exact (show (q:ℝ)≤4*(d:ℝ) by exact_mod_cast small).trans (by linarith)
  have scale (j : Fin 5) : (q:ℝ)^j.val≤S^4 :=
    (pow_le_pow_left₀ (by positivity) sq _).trans (pow_le_pow_right₀ one (by omega))
  have major : H≤5*S^4*H := by
    have min : 1≤S^4 := one_le_pow₀ one
    exact le_mul_of_one_le_left nonneg (by linarith)
  refine ⟨_,live,?_,?_⟩
  · rw [←identity]
    apply curveBinaryResultantHeight _ _ _ _ _ (nonneg.trans major) (fun j => (height i j).trans major)
    intro k
    rw [Polynomial.aeval_homogenize_X_one _ qdeg]
    simp only [Q,Polynomial.finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    calc
      _ ≤ ∑ j : Fin 5, |(q:ℝ)^j.val*((p j).coeff k:ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5,S^4*H := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (show 0≤(q:ℝ)^j.val by positivity)]
        exact mul_le_mul (scale j) (height j k) (abs_nonneg _) (by positivity)
      _ = 5*S^4*H := by simp; ring
  · intro z cop g common
    rw [←identity]
    apply curveBinaryContentDivides (hom i) (Polynomial.isHomogeneous_homogenize Q) (Or.inl hd.ne') z cop g (common i)
    simp only [Q,Polynomial.homogenize_finsetSum,Polynomial.homogenize_smul,lift,map_sum,map_zsmul,smul_eq_mul]
    exact dvd_sum fun j _ => (common j).mul_left _

end
end SquareFreeQuintic
