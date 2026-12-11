/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonTangentTransport
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! Differential of a plane restriction at a point on one of its factors. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial TrivSqZeroExt
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ

private def planeDualPair (x y : ℂ) : B := ⟨x,y⟩

set_option maxHeartbeats 1000000 in
/-- A tangent to the fixed equation that changes a vanishing line factor
at unit speed forces the product of the other two factors to vanish. -/
theorem cubicCommonPlaneFactorDerivative (F : P₄) (g : Fin 4 ↪ Fin 5) (c : V)
    (i j k l m : Fin 5) (a b : ℂ)
    (formula : ∀ w : V, w i = 0 → (∑ r,c r*w r = 0) →
      aeval (w ∘ g) F = (c j*w j)*(c k*w k)*(a*(c l*w l)+b*(c m*w m)))
    (p v : V) (pPlane : p i = 0) (vPlane : v i = 0)
    (linearP : ∑ r,c r*p r = 0) (linearV : ∑ r,c r*v r = 0)
    (atZero : c j*p j = 0) (speed : c j*v j = 1)
    (tangent : aeval (cubicDualPoint p v ∘ g) F = 0) :
    (c k*p k)*(a*(c l*p l)+b*(c m*p m)) = 0 := by
  let z (r : Fin 5) := Polynomial.C (p r)+Polynomial.C (v r)*Polynomial.X
  let Y (r : Fin 5) := Polynomial.C (c r)*z r
  let P := aeval (z ∘ g) F
  have equality : P = Y j*Y k*(Polynomial.C a*Y l+Polynomial.C b*Y m) := by
    apply Polynomial.funext
    intro t
    have distribute (r : Fin 5) : c r*(t*v r) = t*(c r*v r) := mul_left_comm _ _ _
    have weight : ∑ r,c r*(p+t • v) r = 0 := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,distribute,
        sum_add_distrib,←mul_sum,linearP,linearV,mul_zero,add_zero]
    have inPlane : (p+t • v) i = 0 := by simp [Pi.add_apply,Pi.smul_apply,pPlane,vPlane]
    have yAt (r : Fin 5) : (Y r).eval t = c r*(p+t • v) r := by
      simp only [Y,z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [mul_comm (v r) t]
    change (aeval (fun r => Polynomial.C ((p ∘ g) r)+Polynomial.C ((v ∘ g) r)*Polynomial.X) F).eval t = _
    rw [eval_aeval_C_add_C_mul_X,←aeval_eq_eval]
    change aeval ((p+t • v) ∘ g) F = _
    rw [formula _ inPlane weight]
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,yAt]
  let ε := planeDualPair 0 1
  let atε : Polynomial ℂ →ₐ[ℂ] B := Polynomial.aeval ε
  have scale (s x y : ℂ) : algebraMap ℂ B s*planeDualPair x y = planeDualPair (s*x) (s*y) := by
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.algebraMap_eq_inl]; rfl
    · rw [DualNumber.snd_mul,TrivSqZeroExt.algebraMap_eq_inl]
      change s*y+0*x = s*y
      rw [zero_mul,add_zero]
  have atZ (r : Fin 5) : atε (z r) = cubicDualPoint p v r := by
    change Polynomial.aeval ε (Polynomial.C (p r)+Polynomial.C (v r)*Polynomial.X) = _
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]
    change algebraMap ℂ B (p r)+algebraMap ℂ B (v r)*planeDualPair 0 1 = _
    rw [scale,mul_zero,mul_one,TrivSqZeroExt.algebraMap_eq_inl]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add]
      change p r+0 = p r
      rw [add_zero]
    · rw [TrivSqZeroExt.snd_add]
      change 0+v r = v r
      rw [zero_add]
  have atY (r : Fin 5) : atε (Y r) = planeDualPair (c r*p r) (c r*v r) := by
    change atε (Polynomial.C (c r)*z r) = _
    rw [map_mul,show atε (Polynomial.C (c r)) = algebraMap ℂ B (c r) from Polynomial.aeval_C _ _,atZ]
    exact scale (c r) (p r) (v r)
  have zero : atε P = 0 := by
    dsimp only [P]
    rw [comp_aeval_apply]
    change aeval (fun r => atε (z (g r))) F = 0
    have coord : (fun r => atε (z (g r))) = cubicDualPoint p v ∘ g := by
      funext r
      exact atZ (g r)
    rw [coord]
    exact tangent
  let W := Y k*(Polynomial.C a*Y l+Polynomial.C b*Y m)
  have image : atε (Y j*W) = 0 := by
    dsimp only [W]
    rw [←mul_assoc,←equality,zero]
  rw [map_mul,atY,atZero,speed] at image
  have fstZero : TrivSqZeroExt.snd (ε*atε W : B) = 0 :=
    congrArg (fun d : B => TrivSqZeroExt.snd d) image
  rw [DualNumber.snd_mul ε (atε W)] at fstZero
  change 0*TrivSqZeroExt.snd (atε W)+1*TrivSqZeroExt.fst (atε W) = 0 at fstZero
  rw [zero_mul,zero_add,one_mul] at fstZero
  let projection : B →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ
  have fstY (r : Fin 5) : projection (atε (Y r)) = c r*p r := by rw [atY]; rfl
  have fstC (s : ℂ) : projection (atε (Polynomial.C s)) = s := by
    rw [show atε (Polynomial.C s) = algebraMap ℂ B s from Polynomial.aeval_C _ _,
      AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply]
  calc
    (c k*p k)*(a*(c l*p l)+b*(c m*p m)) = projection (atε W) := by
      simp only [W,map_mul,map_add,fstY,fstC]
    _ = 0 := fstZero

end
end SquareFreeQuintic
