/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicRulings
import Mathlib.Tactic

/-! The standard cubic models in homogeneous parameters, including the ruling at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The homogeneous parametrization, with base parameters `a,b` and ruling
coefficients `s,u`. The cone is the model with `cone = true`. -/
def cubicModelPoint {R : Type*} [CommRing R] (cone : Bool) (a b s u : R) : Fin 5 → R :=
  if cone then ![s*a^3,s*a^2*b,s*a*b^2,s*b^3,u] else ![s*a,s*b,u*a^2,u*a*b,u*b^2]

/-- The three standard quadratic minors, with the coordinate orders of
`minimalCubicSurface`. -/
def cubicModelEquations {R : Type*} [CommRing R] (cone : Bool) (z : Fin 5 → R) : Prop :=
  if cone then z 0*z 2=z 1^2 ∧ z 0*z 3=z 1*z 2 ∧ z 1*z 3=z 2^2
  else z 2*z 4=z 3^2 ∧ z 2*z 1=z 3*z 0 ∧ z 0*z 4=z 1*z 3

/-- The coordinate permutation interchanging the two base parameters. -/
def cubicModelReverse (cone : Bool) : Equiv.Perm (Fin 5) :=
  if cone then (Equiv.swap 0 3).trans (Equiv.swap 1 2)
  else (Equiv.swap 0 1).trans (Equiv.swap 2 4)

private theorem reverseCoordinates {R : Type*} (z : Fin 5 → R) :
    z ∘ cubicModelReverse false=![z 1,z 0,z 4,z 3,z 2] ∧
      z ∘ cubicModelReverse true=![z 3,z 2,z 1,z 0,z 4] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem cubicModelReverse_involutive (cone : Bool) : Function.Involutive (cubicModelReverse cone) := by
  intro i
  cases cone <;> fin_cases i <;> rfl

theorem cubicModelReverse_point {R : Type*} [CommRing R] (cone : Bool) (a b s u : R) :
    cubicModelPoint cone a b s u ∘ cubicModelReverse cone = cubicModelPoint cone b a s u := by
  cases cone
  · rw [(reverseCoordinates _).1]
    funext i; fin_cases i <;> simp [cubicModelPoint,mul_comm,mul_left_comm]
  · rw [(reverseCoordinates _).2]
    funext i; fin_cases i <;> simp [cubicModelPoint,mul_assoc,mul_comm]

theorem cubicModelReverse_equations {R : Type*} [CommRing R] (cone : Bool) (z : Fin 5 → R)
    (h : cubicModelEquations cone z) : cubicModelEquations cone (z ∘ cubicModelReverse cone) := by
  cases cone
  · rw [(reverseCoordinates _).1]
    change z 4*z 2=z 3^2 ∧ z 4*z 0=z 3*z 1 ∧ z 1*z 2=z 0*z 3
    exact ⟨(mul_comm ..).trans h.1,(mul_comm ..).trans (h.2.2.trans (mul_comm ..)),
      (mul_comm ..).trans (h.2.1.trans (mul_comm ..))⟩
  · rw [(reverseCoordinates _).2]
    change z 3*z 1=z 2^2 ∧ z 3*z 0=z 2*z 1 ∧ z 2*z 0=z 1^2
    exact ⟨(mul_comm ..).trans h.2.2,(mul_comm ..).trans (h.2.1.trans (mul_comm ..)),(mul_comm ..).trans h.1⟩

theorem cubicModelPoint_equations {R : Type*} [CommRing R] (cone : Bool) (a b s u : R) :
    cubicModelEquations cone (cubicModelPoint cone a b s u) := by
  cases cone <;> simp [cubicModelEquations,cubicModelPoint] <;> exact ⟨by ring,by ring,by ring⟩

private theorem leftRatio {R : Type*} [CommRing R] (p q : R) (h : IsUnit p) :
    p*(↑(h.unit⁻¹) * q)=q := by
  calc
    p*(↑(h.unit⁻¹)*q) = (↑h.unit:R)*(↑(h.unit⁻¹)*q) := congrArg (fun a => a*(↑(h.unit⁻¹)*q)) h.unit_spec.symm
    _ = q := by rw [←mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

/-- The affine cone charts with first coordinate a unit. The formula
applies over arbitrary coefficient rings, in particular over dual numbers. -/
theorem cubicModelChartFirst {R : Type*} [CommRing R] (cone : Bool) (z : Fin 5 → R)
    (eqn : cubicModelEquations cone z) (live : IsUnit (z 0)) :
    cubicModelPoint cone 1 (↑(live.unit⁻¹)*z 1) (z 0) (if cone then z 4 else z 2) = z := by
  let t := ↑(live.unit⁻¹)*z 1
  have ht : z 0*t=z 1 := leftRatio _ _ live
  cases cone
  · have h₃ : z 3=z 2*t := by
      apply live.mul_left_cancel
      rcases (show _ ∧ _ ∧ _ from eqn) with ⟨_, h, _⟩
      change z 2*z 1=z 3*z 0 at h
      linear_combination -h-z 2*ht
    have h₄ : z 4=z 2*t^2 := by
      apply live.mul_left_cancel
      have h : z 0*z 4=z 1*z 3 := eqn.2.2
      rw [h,h₃,←ht]; ring
    funext i; fin_cases i <;> simp [cubicModelPoint,←show t=↑(live.unit⁻¹)*z 1 from rfl,ht,h₃,h₄]
  · have h₂ : z 2=z 0*t^2 := by
      apply live.mul_left_cancel
      have h : z 0*z 2=z 1^2 := eqn.1
      rw [h,←ht]; ring
    have h₃ : z 3=z 0*t^3 := by
      apply live.mul_left_cancel
      have h : z 0*z 3=z 1*z 2 := eqn.2.1
      rw [h,h₂,←ht]; ring
    funext i; fin_cases i <;> simp [cubicModelPoint,←show t=↑(live.unit⁻¹)*z 1 from rfl,ht,h₂,h₃]

/-- The other finite affine cone chart for the scroll. -/
theorem cubicModelScrollChart {R : Type*} [CommRing R] (z : Fin 5 → R)
    (eqn : cubicModelEquations false z) (live : IsUnit (z 2)) :
    cubicModelPoint false 1 (↑(live.unit⁻¹)*z 3) (z 0) (z 2) = z := by
  let t := ↑(live.unit⁻¹)*z 3
  have ht : z 2*t=z 3 := leftRatio _ _ live
  have h₁ : z 1=z 0*t := by
    apply live.mul_left_cancel
    have h : z 2*z 1=z 3*z 0 := eqn.2.1
    rw [h,←ht]; ring
  have h₄ : z 4=z 2*t^2 := by
    apply live.mul_left_cancel
    have h : z 2*z 4=z 3^2 := eqn.1
    rw [h,←ht]; ring
  funext i; fin_cases i <;> simp [cubicModelPoint,←show t=↑(live.unit⁻¹)*z 3 from rfl,ht,h₁,h₄]

/-- Every point of the quadratic equations has homogeneous ruling coordinates,
including points at infinity and the cone vertex. -/
theorem cubicModelPoint_of_equations (cone : Bool) (z : Fin 5 → ℂ) (eqn : cubicModelEquations cone z) :
    ∃ a b s u : ℂ,(a=1 ∨ a=0 ∧ b=1) ∧ cubicModelPoint cone a b s u=z := by
  by_cases first : z 0≠0
  · refine ⟨1,↑(first.isUnit.unit⁻¹)*z 1,z 0,(if cone then z 4 else z 2),Or.inl rfl,?_⟩
    exact cubicModelChartFirst cone z eqn first.isUnit
  push Not at first
  cases cone
  · by_cases fibre : z 2≠0
    · refine ⟨1,↑(fibre.isUnit.unit⁻¹)*z 3,z 0,z 2,Or.inl rfl,?_⟩
      exact cubicModelScrollChart z eqn fibre.isUnit
    push Not at fibre
    have h : z 2*z 4=z 3^2 := eqn.1
    rw [fibre,zero_mul] at h
    have mid := (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
    refine ⟨0,1,z 1,z 4,Or.inr ⟨rfl,rfl⟩,?_⟩
    funext i; fin_cases i <;> simp [cubicModelPoint,first,fibre,mid]
  · have h : z 0*z 2=z 1^2 := eqn.1
    rw [first,zero_mul] at h
    have second := (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
    have h' : z 1*z 3=z 2^2 := eqn.2.2
    rw [second,zero_mul] at h'
    have third := (pow_eq_zero_iff (by decide : 2≠0)).mp h'.symm
    refine ⟨0,1,z 3,z 4,Or.inr ⟨rfl,rfl⟩,?_⟩
    funext i; fin_cases i <;> simp [cubicModelPoint,first,second,third]

end
end SquareFreeQuintic
