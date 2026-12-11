/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-! Fixed point factors of the plane zero-cycle Chow forms. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset
open scoped Topology
noncomputable section

/-- In the finite coefficient space of bounded-degree polynomials, divisibility
by a fixed polynomial is closed. The polynomials may have different degrees. -/
theorem fibreCentreLimitDivisor (d : ℕ) (F : MvPolynomial (Fin 3) ℂ)
    (P : ℕ → restrictTotalDegree (Fin 3) ℂ d) (Q : restrictTotalDegree (Fin 3) ℂ d)
    (conv : ∀ s, Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (divides : ∀ᶠ n in atTop, F ∣ (P n).val) : F ∣ Q.val := by
  classical
  let V := restrictTotalDegree (Fin 3) ℂ d
  let E := (basisRestrictTotalDegree (Fin 3) ℂ d).equivFun
  let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {F}
  let U := (I.restrictScalars ℂ).comap V.subtype
  have limit : Tendsto (fun n => E (P n)) atTop (𝓝 (E Q)) := by
    apply tendsto_pi_nhds.mpr
    intro s
    simpa only [E, Module.Basis.equivFun_apply, basisRestrictTotalDegree_repr_apply] using conv s.val
  have member : E Q ∈ U.map E.toLinearMap :=
    (U.map E.toLinearMap).isClosed_of_finiteDimensional.mem_of_tendsto limit
      (divides.mono fun n h => ⟨P n,Ideal.mem_span_singleton.mpr h,rfl⟩)
  obtain ⟨q,hq,eqn⟩ := member
  exact Ideal.mem_span_singleton.mp (E.injective eqn ▸ hq : Q.val∈I)

/-- The homogeneous incidence form of the point [1 : −x₀ : −x₁] in a
chosen affine chart, expressed as a monic linear polynomial in the first
dual variable. -/
def fibreCentrePointForm (x : Fin 2 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  (finSuccEquiv ℂ 2).symm (Polynomial.X - Polynomial.C (∑ i, C (x i)*X i))

private theorem primeForm (x : Fin 2 → ℂ) : Prime (fibreCentrePointForm x) :=
  (MulEquiv.prime_iff (finSuccEquiv ℂ 2).symm).mpr (Polynomial.prime_X_sub_C _)

private theorem pointOfDivides {x y : Fin 2 → ℂ} (h : fibreCentrePointForm x ∣ fibreCentrePointForm y) : x=y := by
  have div := map_dvd (finSuccEquiv ℂ 2) h
  simp only [fibreCentrePointForm,AlgEquiv.apply_symm_apply] at div
  have same := Polynomial.dvd_iff_isRoot.mp div
  simp only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] at same
  funext j
  have ev := congrArg (aeval (R := ℂ) (Pi.single j 1 : Fin 2 → ℂ)) same
  fin_cases j <;> simpa [Pi.single_apply] using ev

/-- A scalar multiple of the Chow form of a plane zero-cycle contains no
more copies of the point factor at `x` than its coefficient in the cycle. -/
theorem fibreCentreChowWeight (x : Fin 2 → ℂ) (w : (Fin 2 → ℂ) →₀ ℕ) (m : ℕ)
    (c : ℂ) (hc : c≠0) (h : fibreCentrePointForm x ^ m ∣
      C c * ∏ y∈w.support, fibreCentrePointForm y ^ w y) : m ≤ w x := by
  classical
  let p := fibreCentrePointForm x
  let T := insert x w.support
  let term (y : Fin 2 → ℂ) := fibreCentrePointForm y ^ w y
  have scale : IsUnit (C c : MvPolynomial (Fin 3) ℂ) := (isUnit_iff_ne_zero.mpr hc).map C
  have product : (∏ y∈T, term y) = ∏ y∈w.support, term y := by
    by_cases hx : x∈w.support
    · simp [T,hx]
    · simp [T,hx,term,Finsupp.notMem_support_iff.mp hx]
  have hT : p ^ m ∣ ∏ y∈T, term y := by
    rw [product]
    exact (primeForm x).pow_dvd_of_dvd_mul_left m (fun hd => (primeForm x).not_isUnit (isUnit_of_dvd_unit hd scale)) h
  have away : ¬p ∣ ∏ y∈T.erase x, term y := (primeForm x).not_dvd_finsetProd fun y hy hd =>
    (Finset.mem_erase.mp hy).1 (pointOfDivides ((primeForm x).dvd_of_dvd_pow hd)).symm
  rw [←Finset.prod_erase_mul T term (Finset.mem_insert_self x _)] at hT
  exact (pow_dvd_pow_iff (primeForm x).ne_zero (primeForm x).not_isUnit).mp
    ((primeForm x).pow_dvd_of_dvd_mul_left m away hT)

/-- The fixed point's lower multiplicity survives coefficientwise convergence
to the Chow form of a proper limit slice, in any common affine point chart
and with arbitrary nonzero scaling of the limit form. -/
theorem fibreCentreSliceWeight (d m : ℕ) (x : Fin 2 → ℂ) (w : (Fin 2 → ℂ) →₀ ℕ)
    (P : ℕ → restrictTotalDegree (Fin 3) ℂ d) (Q : restrictTotalDegree (Fin 3) ℂ d)
    (conv : ∀ s, Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (fixed : ∀ᶠ n in atTop, fibreCentrePointForm x ^ m ∣ (P n).val)
    (c : ℂ) (hc : c≠0) (cycle : Q.val = C c * ∏ y∈w.support, fibreCentrePointForm y ^ w y) : m≤w x := by
  apply fibreCentreChowWeight x w m c hc
  rw [←cycle]
  exact fibreCentreLimitDivisor d _ P Q conv fixed

end
end SquareFreeQuintic
