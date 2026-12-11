/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineEvaluation
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPlaneScheme
import Mathlib.Tactic

/-! The residual line in the same affine chart as the first common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₁" => Polynomial ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

set_option maxHeartbeats 1500000 in
/-- In the chart with the second live coordinate set to one, the
residual line has just one identically zero left coordinate. It meets
the first common line at the same value of their shared affine parameter. -/
theorem cubicCommonResidualLineEvaluation (e r : Equiv.Perm (Fin 5))
    (r₀ : r 0 = e 0) (r₁ : r 1 = e 1) (r₂ : r 2 = e 4) (r₄ : r 4 = e 2)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (F : P₄) (A B : ℂ) (anz : A ≠ 0) (bnz : B ≠ 0)
    (formula : ∀ w : Fin 5 → ℂ, w (e 0) = 0 → (∑ i, c i * w i = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = w (e 1) * w (e 4) * (A * w (e 2) + B * w (e 3))) :
    let x := cubicCommonPivotCoordinates e c F 2
    ∃ (u : ℂ) (line : CubicCommonPivotRing F 2 →ₐ[ℂ] P₁),
      (∀ i, line (x i) = 0 ↔ i = e 0) ∧ line (x (e 4)) = Polynomial.X ∧
      ∀ i, (line (x i)).eval u = (cubicCommonLineCoordinates r c i).eval u := by
  intro x
  let s := (Equiv.swap (1 : Fin 5) 3).trans e
  have s₀ : s 0 = e 0 := by
    simp [s, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3)]
  have s₁ : s 1 = e 3 := by simp [s]
  have s₂ : s 2 = e 2 := by
    simp [s, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 5) ≠ 1) (by decide : (2 : Fin 5) ≠ 3)]
  have s₃ : s 3 = e 1 := by simp [s]
  have s₄ : s 4 = e 4 := by
    simp [s, Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 5) ≠ 1) (by decide : (4 : Fin 5) ≠ 3)]
  let v := -A / B
  let Y := cubicCommonSpaceLift s c (![0, Polynomial.C v, 1, Polynomial.X] : Fin 4 → P₁)
  have y₀ : Y (e 0) = 0 := by rw [← s₀]; simp [Y, cubicCommonSpaceLift]
  have y₂ : Y (e 2) = 1 := by rw [← s₂]; simp [Y, cubicCommonSpaceLift]
  have y₃ : Y (e 3) = Polynomial.C v := by rw [← s₁]; simp [Y, cubicCommonSpaceLift]
  have y₄ : Y (e 4) = Polynomial.X := by rw [← s₄]; simp [Y, cubicCommonSpaceLift]
  have y₁ : Y (e 1) = -(Polynomial.C (c (e 1))⁻¹ *
      (Polynomial.C (c (e 3)) * Polynomial.C v + Polynomial.C (c (e 2)) +
        Polynomial.C (c (e 4)) * Polynomial.X)) := by
    have index : s.symm (e 1) = 3 := by rw [← s₃, Equiv.symm_apply_apply]
    simp [Y, cubicCommonSpaceLift, index, s₀, s₁, s₂, s₃, s₄, Polynomial.algebraMap_eq]
  have rel : ∑ i, algebraMap ℂ P₁ (c i) * Y i = 0 := cubicCommonSpaceLiftRelation s c (live _) _
  have last : algebraMap ℂ P₁ A * Y (e 2) + algebraMap ℂ P₁ B * Y (e 3) = 0 := by
    have scalar : A + B * v = 0 := by
      dsimp only [v]
      rw [mul_div_cancel₀ _ bnz, add_neg_cancel]
    rw [y₂, y₃, Polynomial.algebraMap_eq, mul_one, ← Polynomial.C_mul, ← Polynomial.C_add,
      scalar, Polynomial.C_0]
  have onY : aeval (Y ∘ cubicCommonPlaneCoordinates e) F = 0 := by
    rw [cubicCommonPlaneRestriction e e c (live _) F A B formula Y y₀ rel, last, mul_zero]
  obtain ⟨line, values, _⟩ := cubicCommonPivotEvaluation e c (live _) F 2 Y y₂ rel onY
  let u := -(c (e 3) * v + c (e 2)) / c (e 4)
  have y₁at : (Y (e 1)).eval u = 0 := by
    have cancel : c (e 4) * u = -(c (e 3) * v + c (e 2)) := mul_div_cancel₀ _ (live _)
    rw [y₁, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      cancel, add_neg_cancel, mul_zero, neg_zero]
  refine ⟨u, line, fun i => ?_, by rw [values, y₄], fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [values, e.injective.eq_iff]
    have y₁nz : Y (e 1) ≠ 0 := by
      intro zero
      have coeff := congrArg (fun f : P₁ => f.coeff 1) zero
      simp [y₁, Polynomial.coeff_C_mul, live] at coeff
    have y₃nz : Y (e 3) ≠ 0 := by
      rw [y₃]
      exact Polynomial.C_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr anz) bnz)
    fin_cases i <;> simp [y₀, y₁nz, y₂, y₃nz, y₄, Polynomial.X_ne_zero]
  · rw [values]
    let z := (Polynomial.aeval u) ∘ Y
    have pointRel : ∑ i, algebraMap ℂ ℂ (c i) * z i = 0 := by
      simpa only [z, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero]
        using congrArg (Polynomial.aeval u) rel
    have t : z (r 2) = u := by simp [z, r₂, y₄]
    have ev := cubicCommonLineCoordinatesEval r c (live _) z (by simp [z, r₀, y₀])
      (by simpa only [z, Function.comp_apply, Polynomial.coe_aeval_eq_eval, r₁] using y₁at)
      (by simp [z, r₄, y₂]) pointRel
    rw [t] at ev
    simpa only [z, Function.comp_apply, Polynomial.coe_aeval_eq_eval] using (congrFun ev i).symm

end
end SquareFreeQuintic
