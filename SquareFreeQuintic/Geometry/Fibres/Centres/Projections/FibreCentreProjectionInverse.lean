/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreAffineIncidence
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Recovering the affine coordinate along a general parallel line from
two derivatives of the primitive chart equation. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

private theorem params {K : Type} [Field K] (t : K) (u : Fin 3 → K) :
    fibreCentreAffineLineParameters t u=![C (u 2)-C t*X 2,X 2,X 1,X 0,C (u 0)-C t*X 0,C (u 1)-C t*X 1] := by
  funext j
  fin_cases j <;> rfl

/-- Differentiation in the third slope, with the point on the line fixed.
The corresponding intercept changes by minus the longitudinal coordinate. -/
theorem fibreCentreLineParameterDerivative {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (P : A₆) :
    let φ := aeval (R := ℂ) (fibreCentreAffineLineParameters t u)
    pderiv 2 (φ P)=φ (pderiv 1 P)-C t*φ (pderiv 0 P) := by
  intro φ
  have var (j : Fin 6) : pderiv 2 (φ (X j))=φ (pderiv 1 (X j))-C t*φ (pderiv 0 (X j)) := by
    fin_cases j <;>
      simp [φ,params,pderiv_X]
  induction P using MvPolynomial.induction_on with
  | C a =>
    change pderiv 2 ((aeval _) (C a))=_
    rw [aeval_C]
    change pderiv 2 (C (algebraMap ℂ K a))=_
    simp
  | add p q hp hq => simp only [map_add,hp,hq]; ring
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,map_add,hp,var]
    ring

/-- The derivative in the third intercept stays nonzero at the generic
incident line, and the ratio of derivatives recovers t in its function field. -/
theorem fibreCentreGenericProjectionInverse {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (q : A₆) (pos : q.degreeOf 0≠0)
    (gen : ∀ P,aeval (fibreCentreAffineLineParameters t u) P=0 ↔ q∣P) :
    let φ := aeval (R := ℂ) (fibreCentreAffineLineParameters t u)
    φ (pderiv 0 q)≠0 ∧ φ (pderiv 1 q)=C t*φ (pderiv 0 q) := by
  intro φ
  have nq : q≠0 := by rintro rfl; simp at pos
  have nd : pderiv 0 q≠0 := by
    intro zero
    have eqn := finSuccEquiv'_pderiv q 0
    rw [zero,map_zero,MvPolynomial.finSuccEquiv'_zero] at eqn
    exact pos ((natDegree_finSuccEquiv q).symm.trans (Polynomial.derivative_eq_zero.mp eqn.symm))
  constructor
  · intro zero
    obtain ⟨r,hr⟩ := (gen _).mp zero
    have nr : r≠0 := by rintro rfl; simp [hr] at nd
    have less := degreeOf_pderiv_le 0 q
    rw [hr,degreeOf_mul_eq nq nr] at less
    omega
  · have rel := fibreCentreLineParameterDerivative t u q
    have zero : φ q=0 := (gen q).mpr dvd_rfl
    change pderiv 2 (φ q)=_ at rel
    rw [zero,map_zero] at rel
    exact sub_eq_zero.mp rel.symm

/-- A nonzero polynomial over the surface field admits a nonempty scalar
polynomial open on which evaluation at complex slopes stays nonzero. -/
theorem fibreCentreScalarOpen {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (nz : P≠0) :
    ∃ B : MvPolynomial (Fin n) ℂ,B≠0 ∧ ∀ c,eval c B≠0 →
      eval (algebraMap ℂ K ∘ c) P≠0 := by
  classical
  obtain ⟨m,hm⟩ := (show P.support.Nonempty from Finset.ne_empty_iff_nonempty.mp (by simpa using nz))
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero ℂ (mem_support_iff.mp hm)
  let B : MvPolynomial (Fin n) ℂ := ∑ d ∈ P.support, monomial d (L (P.coeff d))
  have value (c : Fin n → ℂ) : eval c B=L (eval (algebraMap ℂ K ∘ c) P) := by
    conv_rhs => rw [eval_eq,map_sum]
    simp only [B,map_sum,eval_monomial,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [Finsupp.prod,←map_pow,←map_prod]
    rw [mul_comm (P.coeff d),←Algebra.smul_def,L.map_smul,smul_eq_mul,mul_comm]
  refine ⟨B,?_,fun c hc zero => hc (by rw [value,zero,map_zero])⟩
  intro zero
  have coeff := congrArg (fun v : MvPolynomial (Fin n) ℂ => v.coeff m) zero
  apply hL
  simpa [B,coeff_sum,coeff_monomial,hm] using coeff

/-- Substitute three fixed complex slopes in the six chart coordinates;
the remaining variables are exactly the three projected intercepts. -/
def fibreCentreParallelChart (c : Fin 3 → ℂ) : A₆ →ₐ[ℂ] A₃ :=
  aeval ![X 2,C (c 2),C (c 1),C (c 0),X 0,X 1]

/-- Generic evaluation commutes with projection onto parallel intercepts. -/
theorem fibreCentreParallelChartAt {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (c : Fin 3 → ℂ) (P : A₆) :
    let b := fun j => u j-t*algebraMap ℂ K (c j)
    aeval b (fibreCentreParallelChart c P)=
      eval (algebraMap ℂ K ∘ c) (aeval (fibreCentreAffineLineParameters t u) P) := by
  intro b
  let ev := (aeval (R := K) (algebraMap ℂ K ∘ c)).restrictScalars ℂ
  change ((aeval b).comp (fibreCentreParallelChart c)) P=(ev.comp (aeval _)) P
  apply DFunLike.congr_fun
  apply algHom_ext
  intro j
  fin_cases j <;> simp [fibreCentreParallelChart,ev,b,params,Function.comp_def]

/-- After specializing the slopes on a nonempty complex open, the ratio
of two polynomials in the three actual intercepts recovers the original t. -/
theorem fibreCentreParallelInverseOpen {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (q : A₆) (pos : q.degreeOf 0≠0)
    (gen : ∀ P,aeval (fibreCentreAffineLineParameters t u) P=0 ↔ q∣P) :
    ∃ B : A₃,B≠0 ∧ ∀ c,eval c B≠0 →
      let b := fun j => u j-t*algebraMap ℂ K (c j)
      let D := fibreCentreParallelChart c (pderiv 0 q)
      let N := fibreCentreParallelChart c (pderiv 1 q)
      aeval b D≠0 ∧ t=aeval b N/aeval b D := by
  obtain ⟨nz,rel⟩ := fibreCentreGenericProjectionInverse t u q pos gen
  obtain ⟨B,hB,good⟩ := fibreCentreScalarOpen _ nz
  refine ⟨B,hB,fun c hc => ?_⟩
  dsimp only
  rw [fibreCentreParallelChartAt,fibreCentreParallelChartAt]
  exact ⟨good c hc,(eq_div_iff (good c hc)).mpr (by rw [rel,map_mul,eval_C])⟩

end
end SquareFreeQuintic
