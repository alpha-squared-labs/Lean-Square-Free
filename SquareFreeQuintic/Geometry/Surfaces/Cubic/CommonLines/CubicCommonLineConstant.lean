/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineFraction
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonClosedPoint
import Mathlib.Tactic

/-! The time ratio restricted to the complete first common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The time ratio on the first common line has a finite expression in
each affine chart. Their parameters are reciprocal, so the restriction
in the actual residue field is constant. -/
theorem cubicCommonTimeRatioConstantOnLine {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (six : d 1 = 6) (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (gen : blockField D.a = ⊤) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, c i • D.a i = 0)
    (F : MvPolynomial (Fin 4) ℂ) (hom : F.IsHomogeneous 3)
    (kernel : ∀ G : MvPolynomial (Fin 4) ℂ,
      fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (sections : ∀ k : Fin 5, ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      ∀ w : Fin 5 → ℂ, w (e k) = 0 → (∑ t, c t * w t = 0) →
        aeval (w ∘ cubicCommonPlaneCoordinates e) F =
          w (e (k+1)) * w (e (k+4)) * (A * w (e (k+2)) + B * w (e (k+3))))
    (onLine : ∀ w : Fin 5 → ℂ, w (e 0) = 0 → w (e 1) = 0 → (∑ k, c k * w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0)
    (smooth : ∀ w : Fin 5 → ℂ, w (e 0) = 0 → w (e 1) = 0 → (∑ k, c k * w k = 0) → w ≠ 0 →
      ∃ v : Fin 5 → ℂ, aeval (cubicDualPoint w v ∘ cubicCommonPlaneCoordinates e) F ≠ 0)
    (C : CubicCommonLineChart D e) (z : C.R)
    (value : algebraMap C.R K z = cubicTimeRatio D (e 0) (e 4)) :
    ∃ s : ℂ, residue C.R z = algebraMap ℂ (ResidueField C.R) s := by
  classical
  let t := residue C.R (C.left (e 2))
  have vt : Transcendental ℂ t := C.parameter
  have one : residue C.R (C.left (e 4)) = 1 := by rw [C.pivot, map_one]
  have onChart (p : Fin 4) (r : Equiv.Perm (Fin 5)) (r₀ : r 0 = e 0) (r₁ : r 1 = e 1)
      (r₄ : r 4 = cubicCommonPlaneCoordinates e p) (u : ℂ)
      (trans : Transcendental ℂ (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4)))) :
      ∃ g h : Polynomial ℂ, h.eval u ≠ 0 ∧
        residue C.R z =
          Polynomial.aeval (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))) g /
            Polynomial.aeval (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))) h := by
    obtain ⟨chart⟩ := cubicCommonAffineChart D gen e c (live _) relation F hom kernel p
    obtain ⟨line, values, parameter, deriv⟩ :=
      cubicCommonAffineLineEvaluation e r c live F hom p r₀ r₁ r₄ onLine smooth
    have zero₀ : line (cubicCommonPivotCoordinates e c F p (e 0)) = 0 := by
      rw [values, ← r₀]
      simp [cubicCommonLineCoordinates, cubicCommonSpaceLift]
    have zero₁ : line (cubicCommonPivotCoordinates e c F p (e 1)) = 0 := by
      rw [values, ← r₁]
      simp [cubicCommonLineCoordinates, cubicCommonSpaceLift]
    obtain ⟨j, dj⟩ := deriv u
    have rep := cubicCommonTimeRatioAtSmoothPoint D full mixed six e known c live F sections
      p chart line zero₀ zero₁ parameter u j dj
    obtain ⟨a, b, nz, eq⟩ := rep
    exact ⟨line a, line b, nz, cubicCommonLineFraction D e r c live F p chart r₀ r₁ r₄ line values
      C z u trans a b nz (value.trans eq)⟩
  have finite (u : ℂ) : ∃ g h : Polynomial ℂ, h.eval u ≠ 0 ∧
      residue C.R z = Polynomial.aeval t g / Polynomial.aeval t h := by
    simpa only [one, div_one, t] using onChart 3 e rfl rfl rfl u
      (by simpa only [one, div_one] using vt)
  let r := (Equiv.swap (2 : Fin 5) 4).trans e
  have r₀ : r 0 = e 0 := by
    simp [r, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4)]
  have r₁ : r 1 = e 1 := by
    simp [r, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 4)]
  have r₂ : r 2 = e 4 := by simp [r]
  have r₄ : r 4 = e 2 := by simp [r]
  have ti : Transcendental ℂ t⁻¹ := fun h => vt (IsAlgebraic.inv_iff.mp h)
  have inverse : ∃ g h : Polynomial ℂ, h.eval 0 ≠ 0 ∧
      residue C.R z = Polynomial.aeval t⁻¹ g / Polynomial.aeval t⁻¹ h := by
    simpa only [r₂, r₄, one, one_div, t] using onChart 2 r r₀ r₁ r₄ 0
      (by simpa only [r₂, r₄, one, one_div] using ti)
  exact scalarOfRegularLineCharts t (residue C.R z) vt finite inverse

end
end SquareFreeQuintic
