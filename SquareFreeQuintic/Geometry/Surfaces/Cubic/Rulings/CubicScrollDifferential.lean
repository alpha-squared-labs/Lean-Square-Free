/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicDualTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicDualTangent
import Mathlib.Tactic

/-! Differentiation of the scroll ruling in its finite base chart. -/

@[expose] public section
namespace SquareFreeQuintic
open TrivSqZeroExt
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ

/-- The derivative in the three ruling parameters, in the order of the
two scalar coefficients with the base parameter between them. -/
def cubicScrollVelocity (r s u : ℂ) (v : Fin 3 → ℂ) : V :=
  ![v 0, v 0*r+s*v 1, v 2, v 2*r+u*v 1, v 2*r^2+2*u*r*v 1]

private def dual (x y : ℂ) : B := ⟨x,y⟩

private theorem dualPairProduct (x y a b : ℂ) :
    dual x y * dual a b=dual (x*a) (x*b+y*a) :=
  TrivSqZeroExt.ext rfl (dualProduct (dual x y) (dual a b))

/-- In each of the five coordinates, the first-order term of the ruling
parametrization is the corresponding row of its derivative. -/
theorem cubicScrollDualPoint (r s u : ℂ) (v : Fin 3 → ℂ) :
    cubicModelPoint false (1:B) ⟨r,v 1⟩ ⟨s,v 0⟩ ⟨u,v 2⟩=
      cubicDualPoint (cubicModelPoint false 1 r s u) (cubicScrollVelocity r s u v) := by
  let b := dual r (v 1)
  let a := dual s (v 0)
  let c := dual u (v 2)
  change cubicModelPoint false (1:B) b a c=_
  have eq : cubicModelPoint false (1:B) b a c = ![a,a*b,c,c*b,c*b^2] := by
    funext j
    fin_cases j <;> simp [cubicModelPoint]
  rw [eq]
  have h₁ : a*b=dual (s*r) (v 0*r+s*v 1) := by
    change dual s (v 0) * dual r (v 1)=_
    rw [dualPairProduct,add_comm]
  have h₃ : c*b=dual (u*r) (v 2*r+u*v 1) := by
    change dual u (v 2) * dual r (v 1)=_
    rw [dualPairProduct,add_comm]
  have h₄ : c*b^2=dual (u*r^2) (v 2*r^2+2*u*r*v 1) := by
    have bb : b*b=dual (r*r) (r*v 1+v 1*r) := dualPairProduct ..
    rw [pow_two,bb]
    change dual u (v 2) * dual (r*r) (r*v 1+v 1*r)=_
    rw [dualPairProduct]
    congr 1 <;> ring
  rw [h₁,h₃,h₄]
  funext j
  fin_cases j <;> simp [cubicDualPoint,cubicModelPoint,cubicScrollVelocity,a,c,dual] <;> rfl

end
end SquareFreeQuintic
