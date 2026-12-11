/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.WindowCellSection
import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
open scoped Classical

/-- Specialize all coefficients before substituting the actual centered
directions and scaled time into the equation. This also applies at scale zero. -/
theorem pairedTaylorSpecialization {r : ℕ} {π : Type*} (roots : Fin (r+1) → ℂ)
    (center : Fin r → MvPolynomial π ℂ) (scale : MvPolynomial π ℂ)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ)) (p : π → ℂ) :
    let U : Fin (r+1) → MvPolynomial (Option (Fin r)) ℂ := Fin.cons 1 (fun i => C (eval p (center i))+X (some i))
    let z : MvPolynomial (Option (Fin r)) ℂ := C (eval p scale)*X none
    let Y := fun i => (1-C (roots i)*z)*∏ j ∈ univ.erase i, (U j)^2
    map (eval p) (pairedTaylorPolynomial roots center scale P) =
      eval₂Hom C (Sum.elim U Y) (map (eval p) P) := by
  intro U z Y
  let U₀ : Fin (r+1) → MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) := Fin.cons 1 (fun i => C (center i)+X (some i))
  let z₀ : MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) := C scale*X none
  let Y₀ := fun i => (1-C (C (roots i))*z₀)*∏ j ∈ univ.erase i, (U₀ j)^2
  have axes i : map (eval p) (U₀ i) = U i := by cases i using Fin.cases <;> simp [U₀,U]
  have vars : (fun i => map (eval p) (Sum.elim U₀ Y₀ i)) = Sum.elim U Y := by
    funext i; cases i with
    | inl j => exact axes j
    | inr j => simp [Y₀,Y,z₀,z,axes]
  change map (eval p) (eval₂Hom C (Sum.elim U₀ Y₀) P) = _
  rw [map_eval₂Hom,vars]
  have cf : (map (σ := Option (Fin r)) (eval p)).comp C = C.comp (eval p) := by ext x <;> simp
  rw [cf,eval₂Hom_map_hom]

/-- On the boundary, multiplying each diagonal summand by its own
coordinate gives the same nonzero product. Differentiating this identity
recovers every nonaxis coefficient from the constant and linear terms. -/
private theorem diagonalJetInjective {r : ℕ} (v u : Fin (r+1) → ℂ)
    (c : Fin (r+1) → ℂ) (D : ℂ) (nz : D ≠ 0) (units : ∀ i, u i ≠ 0)
    (der : Fin r → Fin (r+1) → ℂ) (dD : Fin r → ℂ)
    (values : ∀ i, u i*v i = D)
    (jets : ∀ k i, u i*der k i + (if i=k.succ then v i else 0) = dD k)
    (zero : ∑ i, c i*v i = 0) (linear : ∀ k, ∑ i, c i*der k i = 0) : c = 0 := by
  have vn i : v i ≠ 0 := fun h => nz (by rw [← values i,h,mul_zero])
  have expr k i : der k i = (dD k/D)*v i - (if i=k.succ then v i/u i else 0) := by
    apply mul_left_cancel₀ (units i)
    rw [mul_sub,mul_comm (dD k/D),← mul_assoc,values]
    rw [show D*(dD k/D) = dD k by field_simp]
    have ji := jets k i
    by_cases h : i=k.succ
    · simp only [h,ite_true] at ji ⊢
      rw [show u k.succ*(v k.succ/u k.succ) = v k.succ by field_simp [units k.succ]]
      linear_combination ji
    · simpa [h] using ji
  have succ (k : Fin r) : c k.succ = 0 := by
    have sum := linear k
    simp_rw [expr,mul_sub,mul_left_comm (c _) (dD k / D)] at sum
    rw [sum_sub_distrib,← mul_sum,zero,mul_zero] at sum
    simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,zero_sub,neg_eq_zero] at sum
    exact (mul_eq_zero.mp sum).resolve_right (div_ne_zero (vn _) (units _))
  rw [Fin.sum_univ_succ] at zero
  simp [succ] at zero
  funext i
  cases i using Fin.cases with
  | zero => exact zero.resolve_right (vn 0)
  | succ k => exact succ k

/-- Every genuine diagonal (1,1) equation has a nonzero constant or
spatial linear Taylor coefficient after clearing all denominators, uniformly
in the choice of time scale, including a vanishing limiting scale. -/
theorem diagonalWindowFirstJet {r : ℕ} (roots c : Fin (r+1) → ℂ) (center : Fin r → ℂ)
    (scale : ℂ) (cn : c ≠ 0) (units : ∀ i, center i ≠ 0) :
    let U : Fin (r+1) → MvPolynomial (Option (Fin r)) ℂ := Fin.cons 1 (fun i => C (center i)+X (some i))
    let z : MvPolynomial (Option (Fin r)) ℂ := C scale*X none
    let T := fun i => U i*((1-C (roots i)*z)*∏ j ∈ univ.erase i, (U j)^2)
    let Q := ∑ i, C (c i)*T i
    Q.coeff 0 ≠ 0 ∨ ∃ i : Fin r, Q.coeff (Finsupp.single (some i) 1) ≠ 0 := by
  intro U z T Q
  let E : MvPolynomial (Option (Fin r)) ℂ →+* ℂ := constantCoeff
  let L (i : Fin r) (P : MvPolynomial (Option (Fin r)) ℂ) := E (pderiv (some i) P)
  let D := ∏ i, (U i)^2
  have one : ∀ i, E (U i) ≠ 0 := by
    intro i; cases i using Fin.cases <;> simp [E,U,units]
  have dn : E D ≠ 0 := by simp [D,prod_ne_zero_iff,one]
  have iden i : U i*T i = D*(1-C (roots i)*z) := by
    dsimp [T,D]
    rw [← mul_prod_erase univ (fun j => (U j)^2) (mem_univ i)]
    ring
  have factor (i) : E (1-C (roots i)*z) = 1 := by simp [E,z]
  have fd (k i) : L k (1-C (roots i)*z) = 0 := by simp [L,E,z]
  have vals i : E (U i)*E (T i) = E D := by simpa only [map_mul,factor,mul_one] using congrArg E (iden i)
  have jets (k : Fin r) (i : Fin (r+1)) :
      E (U i)*L k (T i)+(if i=k.succ then E (T i) else 0) = L k D := by
    have eqn := congrArg (L k) (iden i)
    have prod (a b) : L k (a*b) = L k a*E b+E a*L k b := by simp only [L,pderiv_mul,map_add,map_mul]
    rw [prod (U i) (T i),prod D (1-C (roots i)*z),factor,fd,mul_one,mul_zero,add_zero] at eqn
    have du : L k (U i) = if i=k.succ then 1 else 0 := by
      cases i using Fin.cases with
      | zero => simp [L,U,(Fin.succ_ne_zero k).symm]
      | succ j =>
        by_cases hj : j=k
        · subst j; simp [L,U,E]
        · simp [L,U,E,hj]
    rw [du,ite_mul,one_mul,zero_mul,add_comm] at eqn
    exact eqn
  by_contra! bad
  apply cn
  apply diagonalJetInjective (fun i => E (T i)) (fun i => E (U i)) c (E D) dn one
    (fun k i => L k (T i)) (fun k => L k D) vals jets
  · have h : E Q = 0 := bad.1
    simpa [Q,E] using h
  · intro k
    have h : L k Q = 0 := by simpa [L,E,constantCoeff_eq,coeff_pderiv] using bad.2 k
    simpa [Q,L,E,pderiv_C_mul] using h

end
end SquareFreeQuintic
