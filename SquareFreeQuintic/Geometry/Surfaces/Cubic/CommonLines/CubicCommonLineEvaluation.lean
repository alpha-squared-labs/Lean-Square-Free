/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonAffinePivot
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicDualTangent
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.DualNumber
import Mathlib.Tactic

/-! Restriction of the two affine cubic charts to the actual common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

set_option maxHeartbeats 1500000 in
/-- Restricting the affine cubic ring to the first common line gives its
polynomial coordinate ring. The derivative witness holds at every
complex point of the resulting affine line. -/
theorem cubicCommonAffineLineEvaluation (e r : Equiv.Perm (Fin 5)) (c : V)
    (live : ∀ i, c i ≠ 0) (F : P₄) (hom : F.IsHomogeneous 3) (p : Fin 4)
    (zero₀ : r 0 = e 0) (zero₁ : r 1 = e 1) (pivot : r 4 = cubicCommonPlaneCoordinates e p)
    (onLine : ∀ w : V, w (e 0) = 0 → w (e 1) = 0 → (∑ k, c k * w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0)
    (smooth : ∀ w : V, w (e 0) = 0 → w (e 1) = 0 → (∑ k, c k * w k = 0) → w ≠ 0 →
      ∃ v : V, aeval (cubicDualPoint w v ∘ cubicCommonPlaneCoordinates e) F ≠ 0) :
    ∃ line : CubicCommonPivotRing F p →ₐ[ℂ] Polynomial ℂ,
      (∀ i, line (cubicCommonPivotCoordinates e c F p i) = cubicCommonLineCoordinates r c i) ∧
      (∃ t, line t = Polynomial.X) ∧
      ∀ u : ℂ, ∃ j : Fin 3, (line (Ideal.Quotient.mk (cubicCommonPivotIdeal F p)
        (pderiv j (TauCeti.dehomogenize p F)))).eval u ≠ 0 := by
  let U := cubicCommonPlaneCoordinates e
  let Y := cubicCommonLineCoordinates r c
  let b (i : Fin 3) := Y (U (p.succAbove i))
  have yp : Y (U p) = 1 := by
    rw [← pivot]
    simp [Y, cubicCommonLineCoordinates, cubicCommonSpaceLift]
  have yrel : ∑ k, algebraMap ℂ (Polynomial ℂ) (c k) * Y k = 0 :=
    cubicCommonSpaceLiftRelation r c (live _) _
  have yzero₀ : Y (e 0) = 0 := by
    rw [← zero₀]
    simp [Y, cubicCommonLineCoordinates, cubicCommonSpaceLift]
  have yzero₁ : Y (e 1) = 0 := by
    rw [← zero₁]
    simp [Y, cubicCommonLineCoordinates, cubicCommonSpaceLift]
  have coords : p.insertNth 1 b = Y ∘ U := by
    funext j
    refine Fin.succAboveCases p ?_ (fun j => ?_) j
    · simpa only [Fin.insertNth_apply_same, Function.comp_apply] using yp.symm
    · rw [Fin.insertNth_apply_succAbove]
      rfl
  let point (u : ℂ) := (Polynomial.aeval u) ∘ Y
  have pointOn (u : ℂ) : aeval (point u ∘ U) F = 0 := by
    apply onLine _ (by simp [point, yzero₀]) (by simp [point, yzero₁])
    simpa only [point, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero,
      Algebra.algebraMap_self, RingHom.id_apply] using congrArg (Polynomial.aeval u) yrel
  have onY : aeval (Y ∘ U) F = 0 := by
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval,
      comp_aeval_apply (f := Y ∘ U) (Polynomial.aeval u) F]
    exact pointOn u
  obtain ⟨line, values, evaluation⟩ :=
    cubicCommonPivotEvaluation e c (live _) F p Y yp yrel onY
  refine ⟨line, values, ⟨cubicCommonPivotCoordinates e c F p (r 2), ?_⟩, fun u => ?_⟩
  · rw [values]
    simp [Y, cubicCommonLineCoordinates, cubicCommonSpaceLift]
  · have pnonzero : point u ≠ 0 := by
      intro eq
      have h := congrFun eq (U p)
      simp [point, yp] at h
    have rel : ∑ k, c k * point u k = 0 := by
      simpa only [point, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero,
        Algebra.algebraMap_self, RingHom.id_apply] using congrArg (Polynomial.aeval u) yrel
    obtain ⟨v, hv⟩ := smooth (point u) (by simp [point, yzero₀]) (by simp [point, yzero₁]) rel pnonzero
    have grad : ∃ j, eval (point u ∘ U) (pderiv j F) ≠ 0 := by
      by_contra! h
      have coord : cubicDualPoint (point u) v ∘ U = fun j =>
          TrivSqZeroExt.inl ((point u ∘ U) j) + TrivSqZeroExt.inr ((v ∘ U) j) := by
        funext j
        ext <;> simp [cubicDualPoint]
      rw [coord, aeval_inl_add_inr, ← aeval_eq_eval, pointOn] at hv
      exact hv (by simp [h])
    let d (j : Fin 3) := ((b j).eval u)
    have tuple : p.insertNth 1 d = point u ∘ U := by
      change p.insertNth 1 d = ((Polynomial.aeval u : Polynomial ℂ →ₐ[ℂ] ℂ) ∘ Y) ∘ U
      rw [Function.comp_assoc, ← coords]
      funext j
      refine Fin.succAboveCases p ?_ (fun k => ?_) j
      · simp [Fin.insertNth_apply_same]
      · simp [Fin.insertNth_apply_succAbove, d, Polynomial.coe_aeval_eq_eval]
    have closed : eval d (TauCeti.dehomogenize p F) = 0 := by
      rw [TauCeti.eval_dehomogenize, tuple, ← aeval_eq_eval, pointOn]
    rw [← tuple] at grad
    obtain ⟨j, hj⟩ := (TauCeti.exists_eval_pderiv_ne_zero_iff_dehomogenize p hom d closed).mp grad
    refine ⟨j, ?_⟩
    rw [evaluation]
    change (aeval b (pderiv j (TauCeti.dehomogenize p F))).eval u ≠ 0
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    simpa only [d, Polynomial.coe_aeval_eq_eval] using hj

end
end SquareFreeQuintic
