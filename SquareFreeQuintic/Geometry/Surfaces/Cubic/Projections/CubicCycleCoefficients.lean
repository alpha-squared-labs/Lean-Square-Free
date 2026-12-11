/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The cubic coefficient calculation in a basis of four
successive differences of the five normalized coordinates. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ

private def omittedExponent (i : Fin 4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else 1

private theorem omittedExponent_apply (i j : Fin 4) :
    omittedExponent i j = if j = i then 0 else 1 := rfl

private theorem degreeThreeSquarefree (d : Fin 4 →₀ ℕ)
    (degree : d.degree = 3) (small : ∀ i, d i ≤ 1) :
    ∃ i, d = omittedExponent i := by
  rw [Finsupp.degree_eq_sum] at degree
  have zero : ∃ i, d i = 0 := by
    by_contra! live
    rw [Fin.sum_univ_four] at degree
    have h₀ := live 0
    have h₁ := live 1
    have h₂ := live 2
    have h₃ := live 3
    omega
  obtain ⟨i, hi⟩ := zero
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  rw [omittedExponent_apply]
  by_cases eq : j = i
  · simpa [eq] using hi
  rw [ite_eq_right eq]
  by_contra ne
  have sums := Finset.sum_erase_add univ d (mem_univ i)
  rw [hi, add_zero, degree] at sums
  have less := Finset.sum_lt_sum (s := (univ : Finset (Fin 4)).erase i)
    (f := d) (g := fun _ => (1 : ℕ)) (fun k _ => small k)
    ⟨j,mem_erase.mpr ⟨eq,mem_univ _⟩,lt_of_le_of_ne (small j) ne⟩
  rw [sums] at less
  simp [card_erase_of_mem (mem_univ i)] at less

private theorem cubicDegreeOneSupport (F : P₄)
    (axis : ∀ i, pderiv i (pderiv i F) = 0)
    (d : Fin 4 →₀ ℕ) (hd : d ∈ F.support) (i : Fin 4) : d i ≤ 1 := by
  by_contra! large
  let e := d - Finsupp.single i 1 - Finsupp.single i 1
  have lift : e + Finsupp.single i 1 + Finsupp.single i 1 = d := by
    ext j
    by_cases eq : j = i
    · subst j
      simp only [e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [e, Finsupp.single_eq_of_ne eq]
  have h := congrArg (fun p : P₄ => p.coeff e) (axis i)
  rw [coeff_pderiv, coeff_pderiv, lift, AddMonoidAlgebra.coeff_zero] at h
  have factor (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (mul_ne_zero (mul_ne_zero (mem_support_iff.mp hd) (factor _)) (factor _)) h

private theorem cubicMultiaffineForm (F : P₄) (hom : F.IsHomogeneous 3)
    (axis : ∀ i, pderiv i (pderiv i F) = 0) :
    let c := fun i => F.coeff (omittedExponent i)
    F = C (c 0)*X 1*X 2*X 3 + C (c 1)*X 0*X 2*X 3 +
      C (c 2)*X 0*X 1*X 3 + C (c 3)*X 0*X 1*X 2 := by
  classical
  intro c
  have injective : Function.Injective omittedExponent := by
    intro i j h
    by_contra ne
    have eq := congrArg (fun d : Fin 4 →₀ ℕ => d j) h
    have unequal : j ≠ i := fun eq => ne eq.symm
    simp [omittedExponent_apply, unequal] at eq
  have expanded : F = ∑ i : Fin 4, monomial (omittedExponent i) (c i) := by
    ext d
    simp only [coeff_sum, coeff_monomial]
    by_cases hd : d ∈ F.support
    · have degree : d.degree = 3 := (hom.degree_eq_sum_deg_support hd).symm
      obtain ⟨i, rfl⟩ := degreeThreeSquarefree d degree (cubicDegreeOneSupport F axis d hd)
      rw [Finset.sum_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [injective.ne hj]
      · simp
    · have zero := notMem_support_iff.mp hd
      rw [zero]
      exact (Finset.sum_eq_zero fun i _ => by split <;> simp_all [c]).symm
  rw [expanded, Fin.sum_univ_four]
  simp only [monomial_eq, Finsupp.prod_pow, Fin.prod_univ_four, omittedExponent_apply]
  norm_num
  ring

private theorem cubicZeroOfSecondPartials (F : P₄) (hom : F.IsHomogeneous 3)
    (axis : ∀ i, pderiv i (pderiv i F) = 0)
    (diagonal : (∑ i : Fin 4, ∑ j : Fin 4, pderiv i (pderiv j F)) = 0) :
    F = 0 := by
  let c := fun i => F.coeff (omittedExponent i)
  have form : F = C (c 0)*X 1*X 2*X 3 + C (c 1)*X 0*X 2*X 3 +
      C (c 2)*X 0*X 1*X 3 + C (c 3)*X 0*X 1*X 2 :=
    cubicMultiaffineForm F hom axis
  have calcDiag : (∑ i : Fin 4, ∑ j : Fin 4, pderiv i (pderiv j F)) =
      2*((C (c 1)+C (c 2)+C (c 3))*X 0 + (C (c 0)+C (c 2)+C (c 3))*X 1 +
        (C (c 0)+C (c 1)+C (c 3))*X 2 + (C (c 0)+C (c 1)+C (c 2))*X 3) := by
    rw [form]
    simp [Fin.sum_univ_four, Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul]
    ring
  rw [calcDiag] at diagonal
  have evalAxis (i : Fin 4) := congrArg (eval (Pi.single i (1 : ℂ))) diagonal
  have eq₀ : c 1 + c 2 + c 3 = 0 := by simpa [Pi.single_apply, mul_eq_zero] using evalAxis 0
  have eq₁ : c 0 + c 2 + c 3 = 0 := by simpa [Pi.single_apply, mul_eq_zero] using evalAxis 1
  have eq₂ : c 0 + c 1 + c 3 = 0 := by simpa [Pi.single_apply, mul_eq_zero] using evalAxis 2
  have eq₃ : c 0 + c 1 + c 2 = 0 := by simpa [Pi.single_apply, mul_eq_zero] using evalAxis 3
  have h₀ : c 0 = 0 := by linear_combination (eq₁ + eq₂ + eq₃ - 2*eq₀)/3
  have h₁ : c 1 = 0 := by linear_combination (eq₀ + eq₂ + eq₃ - 2*eq₁)/3
  have h₂ : c 2 = 0 := by linear_combination (eq₀ + eq₁ + eq₃ - 2*eq₂)/3
  have h₃ : c 3 = 0 := by linear_combination (eq₀ + eq₁ + eq₂ - 2*eq₃)/3
  simp [form, h₀, h₁, h₂, h₃]

private theorem cubicSecondDirectionalZero (F : P₄) (v : Fin 4 → ℂ)
    (affine : ∀ z : Fin 4 → ℂ,
      (aeval (fun i => Polynomial.C (z i) + Polynomial.C (v i)*Polynomial.X) F).natDegree ≤ 1) :
    (∑ i, v i • pderiv i (∑ j, v j • pderiv j F)) = 0 := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  let A : P₄ →ₐ[ℂ] Polynomial ℂ :=
    aeval (fun i => Polynomial.C (z i) + Polynomial.C (v i)*Polynomial.X)
  have zero : Polynomial.derivative (Polynomial.derivative (A F)) = 0 :=
    Polynomial.iterate_derivative_eq_zero ((affine z).trans_lt (by decide : 1 < 2))
  change Polynomial.derivative (Polynomial.derivative (aeval _ F)) = 0 at zero
  rw [derivative_aeval_C_add_C_mul_X, derivative_aeval_C_add_C_mul_X] at zero
  have constant := congrArg (fun Q : Polynomial ℂ => Q.eval 0) zero
  simpa only [eval_aeval_C_add_C_mul_X, zero_smul, add_zero, Polynomial.eval_zero, map_zero]
    using constant

set_option maxHeartbeats 550000 in
/-- In four difference coordinates, linear restrictions in the four
coordinate directions and in their sum force a homogeneous cubic to vanish. -/
theorem cubicFiveCycleCoefficients (F : P₄) (hom : F.IsHomogeneous 3)
    (axis : ∀ (i : Fin 4) (z : Fin 4 → ℂ),
      (aeval (fun j => Polynomial.C (z j) +
        Polynomial.C ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) j)*Polynomial.X) F).natDegree ≤ 1)
    (diagonal : ∀ z : Fin 4 → ℂ,
      (aeval (fun j => Polynomial.C (z j) + Polynomial.C (-1 : ℂ)*Polynomial.X) F).natDegree ≤ 1) :
    F = 0 := by
  refine cubicZeroOfSecondPartials F hom ?_ ?_
  · intro i
    simpa [Pi.single_apply] using cubicSecondDirectionalZero F (Pi.single i 1) (axis i)
  · simpa [Finset.sum_neg_distrib] using cubicSecondDirectionalZero F (fun _ => -1) diagonal

end
end SquareFreeQuintic
