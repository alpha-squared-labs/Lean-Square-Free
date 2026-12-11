/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import Mathlib.Tactic

/-! Two distinct coordinate intersections force independent first Taylor terms. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "P" => Fin 2 → ℂ

/-- A coordinate equation translated to a point of its zero set. -/
def quadricCentredForm (h : Fin 2) (a : ℂ) (u : P) : A :=
  C a * (X 0 * X h) + C (u 0) * X 0 + C (u 1) * X 1

private theorem quadricCentredFormEval (h : Fin 2) (a : ℂ) (u x : P) :
    eval x (quadricCentredForm h a u) = a * (x 0 * x h) + u 0 * x 0 + u 1 * x 1 := by
  simp [quadricCentredForm]

private theorem notUnitOfEvalZero (x : P) {f : A} (zero : eval x f = 0) : ¬ IsUnit f := by
  intro unit
  have mapped := unit.map (eval x)
  rw [zero] at mapped
  exact not_isUnit_zero mapped

private theorem dependentPairCoefficients (u v : P)
    (det : u 0 * v 1 - u 1 * v 0 = 0) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      s * u 0 + t * v 0 = 0 ∧ s * u 1 + t * v 1 = 0 := by
  by_cases zero : v 0 = 0 ∧ u 0 = 0
  · rcases zero with ⟨hv,hu⟩
    by_cases rest : v 1 = 0 ∧ u 1 = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [hu],by simp [rest.2]⟩
    · have live : v 1 ≠ 0 ∨ -u 1 ≠ 0 := by
        by_cases hv : v 1 = 0
        · exact Or.inr (neg_ne_zero.mpr fun hu => rest ⟨hv,hu⟩)
        · exact Or.inl hv
      exact ⟨v 1,-u 1,live,by simp [hu,hv],by ring⟩
  · have live : v 0 ≠ 0 ∨ -u 0 ≠ 0 := by
      by_cases hv : v 0 = 0
      · exact Or.inr (neg_ne_zero.mpr fun hu => zero ⟨hv,hu⟩)
      · exact Or.inl hv
    exact ⟨v 0,-u 0,live,by ring,by linear_combination -det⟩

set_option maxHeartbeats 950000 in
private theorem centredPairDetNe (h : Fin 2) (a b : ℂ) (u v y : P) (ny : y ≠ 0)
    (cop : IsRelPrime (quadricCentredForm h a u) (quadricCentredForm h b v))
    (fzero : eval y (quadricCentredForm h a u) = 0) (gzero : eval y (quadricCentredForm h b v) = 0) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  intro det
  let f := quadricCentredForm h a u
  let g := quadricCentredForm h b v
  obtain ⟨s,t,live,zero0,zero1⟩ := dependentPairCoefficients u v det
  have combo : C s * f + C t * g = C (s*a+t*b)*(X 0*X h) := by
    calc
      _ = C (s*a+t*b)*(X 0*X h) + C (s*u 0+t*v 0)*X 0 + C (s*u 1+t*v 1)*X 1 := by
        simp only [f,g,quadricCentredForm,map_add,map_mul]
        ring
      _ = _ := by simp [zero0,zero1]
  have liveQuad : s*a+t*b ≠ 0 := by
    intro dead
    have eq : C s*f + C t*g = 0 := by simpa only [dead,map_zero,zero_mul] using combo
    by_cases sn : s = 0
    · have tn := live.resolve_left (fun nz => nz sn)
      have scaled : C t*g = 0 := by simpa only [sn,map_zero,zero_mul,zero_add] using eq
      have gz : g = 0 := (mul_eq_zero.mp scaled).resolve_left (fun z => tn (C_eq_zero.mp z))
      have divides : f ∣ g := by rw [gz]; exact dvd_zero f
      exact notUnitOfEvalZero y fzero (cop dvd_rfl divides)
    · have div : g ∣ C s * f := by
        refine ⟨-C t,?_⟩
        linear_combination eq
      have unit : IsUnit (C s : A) := (IsUnit.mk0 s sn).map C
      exact notUnitOfEvalZero y gzero (cop (unit.dvd_mul_left.mp div) dvd_rfl)
  have yy : y 0*y h = 0 := by
    have eq := congrArg (eval y) combo
    simp only [map_add,map_mul,eval_C,eval_X,show eval y f=0 from fzero,show eval y g=0 from gzero,
      mul_zero,add_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left liveQuad
  rw [quadricCentredFormEval,yy,mul_zero,zero_add] at fzero gzero
  by_cases off : y 0 = 0
  · have yn : y 1 ≠ 0 := fun zero => ny (funext (fun k => by fin_cases k <;> assumption))
    have coeff (l : P) (eq : l 0*y 0+l 1*y 1=0) : l 1 = 0 := by
      rw [off,mul_zero,zero_add] at eq
      exact (mul_eq_zero.mp eq).resolve_right yn
    have divides (r : ℂ) (l : P) (z : l 1 = 0) : (X 0 : A) ∣ quadricCentredForm h r l := by
      refine ⟨C r*X h+C (l 0),?_⟩
      simp only [quadricCentredForm,z,map_zero,zero_mul,add_zero]
      ring
    exact notUnitOfEvalZero (0 : P) (f := X 0) (by simp)
      (cop (divides a u (coeff u fzero)) (divides b v (coeff v gzero)))
  · have off' : y h = 0 := (mul_eq_zero.mp yy).resolve_left off
    have h1 : h = 1 := by
      fin_cases h
      · exact (off off').elim
      · rfl
    subst h
    have coeff (l : P) (eq : l 0*y 0+l 1*y 1=0) : l 0 = 0 := by
      rw [off',mul_zero,add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right off
    have divides (r : ℂ) (l : P) (z : l 0 = 0) : (X 1 : A) ∣ quadricCentredForm 1 r l := by
      refine ⟨C r*X 0+C (l 1),?_⟩
      simp only [quadricCentredForm,z,map_zero,zero_mul,add_zero]
      ring
    exact notUnitOfEvalZero (0 : P) (f := X 1) (by simp)
      (cop (divides a u (coeff u fzero)) (divides b v (coeff v gzero)))

private theorem centredFormFirstComponent (h : Fin 2) (a : ℂ) (u : P) :
    homogeneousComponent 1 (quadricCentredForm h a u) = fibreCentreLinearEquation u := by
  have high : (C a*(X 0*X h) : A).IsHomogeneous 2 :=
    (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  have first (j : Fin 2) : (C (u j)*X j : A).IsHomogeneous 1 :=
    (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have vanish : homogeneousComponent 1 (C a*(X 0*X h) : A) = 0 := by
    apply homogeneousComponent_eq_zero'
    intro d hd
    have d₂ : d.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]
      exact high (mem_support_iff.mp hd)
    omega
  rw [quadricCentredForm,map_add,map_add,vanish,
    homogeneousComponent_eq_self (first 0),homogeneousComponent_eq_self (first 1),zero_add]
  simp only [fibreCentreLinearEquation,Fin.sum_univ_two]

set_option maxHeartbeats 900000 in
private theorem centredChartExpansion (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V)
    (E : W ≃ₗ[ℂ] W) (i : Fin 5) (x : P) (zero : eval x (quadricChartCoordinate h e c E i) = 0) :
    ∃ b : ℂ, taylor x (quadricChartCoordinate h e c E i) =
      quadricCentredForm h b (fun k => eval x (pderiv k (quadricChartCoordinate h e c E i))) := by
  let w (l : Fin 4) := cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i
  let f := quadricChartCoordinate h e c E i
  have shape : f = C (w 0)*(X 0*X h)+C (w 1)*X 0+C (w 2)*X 1+C (w 3) :=
    coordinateExpression h e c E i
  let u : P := ![w 1+w 0*x h+(if h=0 then w 0*x 0 else 0),w 2+(if h=1 then w 0*x 0 else 0)]
  change eval x f = 0 at zero
  have exp : taylor x f = quadricCentredForm h (w 0) u := by
    have c0 : w 0*(x 0*x h)+w 1*x 0+w 2*x 1+w 3 = 0 := by
      simpa only [shape,map_add,map_mul,eval_C,eval_X] using zero
    calc
      _ = quadricCentredForm h (w 0) u + C (w 0*(x 0*x h)+w 1*x 0+w 2*x 1+w 3) := by
        rw [shape]
        rcases (show ∀ k : Fin 2, k=0 ∨ k=1 by decide) h with rfl | rfl <;>
          simp only [quadricCentredForm,u,map_add,map_mul,taylor_X,taylor_C,
            Matrix.cons_val_zero,Matrix.cons_val_one,show (0:Fin 2) ≠ 1 by decide,
            show (1:Fin 2) ≠ 0 by decide,ite_true,ite_false,map_zero] <;> ring
      _ = _ := by rw [c0,map_zero,add_zero]
  have lin (v : P) (k : Fin 2) : eval (Pi.single k 1) (fibreCentreLinearEquation v) = v k := by
    fin_cases k <;> simp [fibreCentreLinearEquation,Fin.sum_univ_two]
  have eq : fibreCentreLinearEquation u =
      fibreCentreLinearEquation (fun k => eval x (pderiv k f)) := by
    rw [← centredFormFirstComponent h (w 0) u,← exp,homogeneousComponent_one_taylor]
    simp only [fibreCentreLinearEquation,smul_eq_C_mul]
  have changeCoeff : u = fun k => eval x (pderiv k f) := by
    funext k
    have e := congrArg (eval (Pi.single k 1)) eq
    rw [lin,lin] at e
    exact e
  exact ⟨w 0,exp.trans (congrArg (quadricCentredForm h (w 0)) changeCoeff)⟩

set_option maxHeartbeats 1300000 in
/-- If two relatively prime chart coordinates vanish at two distinct points,
their linear Taylor terms at either point have nonzero determinant. -/
theorem quadricChartPairDerivativeDet {h : Fin 2} {e : Equiv.Perm (Fin 5)} {c : V} {E : W ≃ₗ[ℂ] W}
    (i j : Fin 5) (p q : P) (different : p ≠ q) :
    let f := quadricChartCoordinate h e c E i
    let g := quadricChartCoordinate h e c E j
    IsRelPrime f g → eval p f = 0 → eval p g = 0 → eval q f = 0 → eval q g = 0 →
    eval p (pderiv 0 f)*eval p (pderiv 1 g) - eval p (pderiv 1 f)*eval p (pderiv 0 g) ≠ 0 := by
  intro f g cop pf pg qf qg
  obtain ⟨a,fa⟩ := centredChartExpansion h e c E i p pf
  obtain ⟨b,gb⟩ := centredChartExpansion h e c E j p pg
  let τ := taylorEquiv p
  have now : IsRelPrime (τ f) (τ g) := by
    intro d hd he
    have unit := cop (by simpa only [AlgEquiv.symm_apply_apply] using map_dvd τ.symm hd)
      (by simpa only [AlgEquiv.symm_apply_apply] using map_dvd τ.symm he)
    simpa only [AlgEquiv.apply_symm_apply] using unit.map τ
  have yneq : q-p ≠ 0 := fun eq => different (sub_eq_zero.mp eq).symm
  have fzero : eval (q-p) (taylor p f) = 0 := by
    rw [eval_taylor,sub_add_cancel,qf]
  have gzero : eval (q-p) (taylor p g) = 0 := by
    rw [eval_taylor,sub_add_cancel,qg]
  simp only [τ,coe_taylorEquiv] at now
  rw [fa,gb] at now
  rw [fa] at fzero
  rw [gb] at gzero
  exact centredPairDetNe h a b _ _ (q-p) yneq now fzero gzero

end
end SquareFreeQuintic
