/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticFactors
public import TauCeti.FieldTheory.RatFunc.FixedField

/-! Removing the denominator from the affine parameter chart at the unique
pole. The incidence pencil retains its common factor until this step. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- A parameter chart in which all finite parameters are off the infinity
divisor. Both blocks have their exact degree and the pencil represents the
rational input function over the ground field. -/
structure CurveSexticAffineChart (θ : Fin 5 → ℂ) where
  left : Fin 5 → ℂ[X]
  right : Fin 5 → ℂ[X]
  left_degree : ∀ i,(left i).natDegree=1
  right_degree : ∀ i,(right i).natDegree=4
  numerator : ℂ[X]
  denominator : ℂ[X]
  incidence : ∀ i,left i^2*right i=numerator-C (θ i)*denominator
  finite_points : ∀ t : ℂ,∃ i,((left i).eval t)^2*(right i).eval t≠((left 0).eval t)^2*(right 0).eval t
  input : RatFunc ℚ
  rational : TauCeti.ratFuncMapRingHom ℚ ℂ input=
    algebraMap ℂ[X] (RatFunc ℂ) numerator/algebraMap ℂ[X] (RatFunc ℂ) denominator

/-- In the pole chart the denominator is a nonzero constant. The numerator
then descends to a rational sextic and each rational parameter representing
an incidence point gives its actual natural input. -/
theorem curveSexticPencilInput (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (F : CurveSexticAffineChart θ) (n : ℕ) (t : ℚ) (l : ℂ)
    (row : ∀ i,((F.left i).eval (t:ℂ))^2*(F.right i).eval (t:ℂ)=l*((n:ℂ)-θ i)) :
    sexticCriticalInput θ n := by
  have ev (v : ℂ) (i : Fin 5) := congrArg (eval v) (F.incidence i)
  simp only [eval_mul,eval_pow,eval_C,eval_sub] at ev
  have nz (v : ℂ) : F.denominator.eval v≠0 := by
    intro h
    obtain ⟨i,ne⟩ := F.finite_points v
    exact ne (by rw [ev,ev,h]; ring)
  have deg : F.denominator.natDegree=0 := by
    by_contra h
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_root F.denominator (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h))]; exact_mod_cast h)
    exact nz v hv
  let d := F.denominator.coeff 0
  have den : F.denominator=C d := eq_C_of_natDegree_eq_zero deg
  have nd : d≠0 := by simpa only [den,eval_C] using nz 0
  let P := F.numerator*C d⁻¹
  have mapped : TauCeti.ratFuncMapRingHom ℚ ℂ F.input=algebraMap ℂ[X] (RatFunc ℂ) P := by
    rw [F.rational,den,div_eq_mul_inv,show P=F.numerator*C d⁻¹ from rfl,map_mul,RatFunc.algebraMap_C,
      RatFunc.algebraMap_C,map_inv₀]
  have coeffs : F.input.num.map (algebraMap ℚ ℂ)=P := by
    have same := congrArg RatFunc.num mapped
    simpa only [TauCeti.ratFuncMapRingHom_eq_mapRingHom,RatFunc.num_mapRingHom,RatFunc.num_algebraMap] using same
  have factors (i) : F.left i^2*(C d⁻¹*F.right i)=F.input.num.map (algebraMap ℚ ℂ)-C (θ i) := by
    rw [coeffs,show F.left i^2*(C d⁻¹*F.right i)=C d⁻¹*(F.left i^2*F.right i) by ring,F.incidence,den]
    dsimp only [P]
    rw [mul_sub,←mul_assoc, mul_comm (C d⁻¹) (C (θ i)),mul_assoc,←C_mul,inv_mul_cancel₀ nd,C_1,mul_one,mul_comm]
  have atPoint (i) : F.numerator.eval (t:ℂ)-θ i*d=l*((n:ℂ)-θ i) := by
    simpa only [den,eval_C] using (ev (t:ℂ) i).symm.trans (row i)
  have pivot : (θ 0-θ 1)*(d-l)=0 := by linear_combination atPoint 1 - atPoint 0
  have dl := sub_eq_zero.mp ((mul_eq_zero.mp pivot).resolve_left (sub_ne_zero.mpr (distinct.ne (by decide))))
  apply sexticCriticalInputOfFactors θ distinct F.input.num F.left (fun i => C d⁻¹*F.right i) F.left_degree
    (fun i => (natDegree_C_mul (inv_ne_zero nd)).trans (F.right_degree i)) factors n t
  have val := atPoint 0
  rw [←dl] at val
  have complex : P.eval (t:ℂ)=(n:ℂ) := by
    simp only [P,eval_mul,eval_C]
    field_simp [nd]
    linear_combination val
  rw [←coeffs] at complex
  have compat := Polynomial.eval_map_apply (p := F.input.num) (algebraMap ℚ ℂ) t
  apply (algebraMap ℚ ℂ).injective
  simpa only [map_natCast] using compat.symm.trans complex

end
end SquareFreeQuintic
