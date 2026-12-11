/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowDiagonalContact
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBinomialColumn

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
open scoped Classical

/-- The cleared power of the i-th coordinate of a biform monomial
on the time-zero face of the paired chart. -/
def windowSpatialExponent {h : ℕ} (m : (Fin h ⊕ Fin h) →₀ ℕ) (i : Fin h) : ℕ :=
  m (.inl i) + 2*∑ j ∈ univ.erase i, m (.inr j)

private theorem boundaryProduct {h : ℕ} {R : Type*} [CommSemiring R]
    (m : (Fin h ⊕ Fin h) →₀ ℕ) (U : Fin h → R) :
    (∏ i, U i^(m (.inl i)))*(∏ i, (∏ j ∈ univ.erase i, U j^2)^(m (.inr i))) =
      ∏ i, (U i)^windowSpatialExponent m i := by
  have col i : (∏ j ∈ univ.erase i, U j^2)^(m (.inr i)) =
      ∏ j, U j^(if i=j then 0 else 2*m (.inr i)) := by
    rw [← prod_pow,← prod_erase univ (f := fun j => U j^(if i=j then 0 else 2*m (.inr i))) (a := i) (by simp)]
    apply prod_congr rfl; intro j hj
    simp [Ne.symm (ne_of_mem_erase hj),pow_mul]
  have row j : (∏ i, U j^(if i=j then 0 else 2*m (.inr i))) =
      U j^(2*∑ i ∈ univ.erase j, m (.inr i)) := by
    rw [← prod_erase univ (f := fun i => U j^(if i=j then 0 else 2*m (.inr i))) (a := j) (by simp),mul_sum,← prod_pow_eq_pow_sum]
    apply prod_congr rfl; intro i hi; simp [ne_of_mem_erase hi]
  simp_rw [col]
  rw [prod_comm (f := fun i j => U j^(if i=j then 0 else 2*m (.inr i)))]
  simp only [row,← prod_mul_distrib,← pow_add,windowSpatialExponent]

/-- Setting the time variable to zero in the cleared equation
leaves the polynomial in the affine direction variables. -/
theorem windowSpatialRestriction {r l s : ℕ} (roots : Fin (r+1) → ℂ) (p : windowEquationParameters r l s → ℂ) :
    let P := map (eval p) (windowEquationFamily r l s)
    let U (j : Fin r) : MvPolynomial (Fin r) ℂ := C (p (.inl (some j)))+X j
    killCompl (f := @some (Fin r)) (Option.some_injective (Fin r)) (map (eval p) (windowClearedEquation l s roots)) =
      ∑ m ∈ P.support, C (P.coeff m)*∏ j, (U j)^windowSpatialExponent m j.succ := by
  intro P U
  let φ := (killCompl (R := ℂ) (f := @some (Fin r)) (Option.some_injective (Fin r))).toRingHom
  let U₀ : Fin (r+1) → MvPolynomial (Option (Fin r)) ℂ := Fin.cons 1 (fun i => C (p (.inl (some i)))+X (some i))
  let U' : Fin (r+1) → MvPolynomial (Fin r) ℂ := Fin.cons 1 U
  let t := C (p (.inl none))*X (σ := Option (Fin r)) none
  have compC : φ.comp C = C := RingHom.ext fun c => killCompl_C _ c
  have someX (i : Fin r) : φ (X (some i)) = X i := by
    change killCompl _ (X (some i)) = _
    rw [← rename_X some i,killCompl_rename_app]
  have noneX : φ (X none) = 0 := by simp [φ,killCompl]
  have axes (i) : φ (U₀ i) = U' i := by
    cases i using Fin.cases with
    | zero => simp [U₀,U']
    | succ j => simp only [U₀,U',U,Fin.cons_succ,map_add,someX]; rw [show φ (C _) = _ from killCompl_C _ _]
  have vars (i) : φ (Sum.elim U₀ (fun j => (1-C (roots j)*t)*∏ k ∈ univ.erase j, (U₀ k)^2) i) =
      Sum.elim U' (fun j => ∏ k ∈ univ.erase j, (U' k)^2) i := by
    cases i with
    | inl i => exact axes _
    | inr i => simp [t,noneX,axes]
  rw [windowClearedEquation,pairedTaylorSpecialization]
  simp only [eval_X]
  change φ (eval₂Hom C (Sum.elim U₀ (fun j => (1-C (roots j)*t)*∏ k ∈ univ.erase j, (U₀ k)^2)) P) = _
  rw [map_eval₂Hom,compC,funext vars]
  conv_lhs => rw [P.as_sum,map_sum]
  apply sum_congr rfl; intro m _
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,boundaryProduct,Fin.prod_univ_succ (fun i => U' i^windowSpatialExponent m i),
    U',Fin.cons_zero,Fin.cons_succ,one_pow,one_mul]

/-- Every spatial Taylor coefficient in the full relation is a binomial
moment of the cleared exponents, with the explicit center factors. -/
theorem windowSpatialCoefficient {r l s : ℕ} (roots : Fin (r+1) → ℂ) (p : windowEquationParameters r l s → ℂ)
    (units : ∀ i : Fin r, p (.inl (some i)) ≠ 0) (u : Fin r →₀ ℕ) :
    let P := map (eval p) (windowEquationFamily r l s)
    let z (j : Fin r) := p (.inl (some j))
    let n (m : (Fin (r+1) ⊕ Fin (r+1)) →₀ ℕ) (j : Fin r) := windowSpatialExponent m j.succ
    (map (eval p) (windowClearedEquation l s roots)).coeff (u.mapDomain some) =
      (∑ m ∈ P.support, (P.coeff m*∏ j, (z j)^n m j)*∏ j, ((n m j).choose (u j):ℂ))*
        ∏ j, (z j)⁻¹^(u j) := by
  intro P z n
  rw [← coeff_killCompl (f := @some (Fin r)) (Option.some_injective (Fin r)),windowSpatialRestriction]
  have factor (i : Fin r) : C (z i)+X i = C (z i)*(1+C (z i)⁻¹*X (R := ℂ) i) := by
    rw [mul_add,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (units i),map_one,one_mul]
  simp only [coeff_sum,sum_mul]
  apply sum_congr rfl; intro m _
  change (C (P.coeff m)*∏ j, (C (z j)+X j)^n m j).coeff u = _
  simp only [factor,mul_pow,prod_mul_distrib,← map_pow,← map_prod,coeff_C_mul,windowBinomialCoefficient,prod_mul_distrib]
  ring

end
end SquareFreeQuintic
