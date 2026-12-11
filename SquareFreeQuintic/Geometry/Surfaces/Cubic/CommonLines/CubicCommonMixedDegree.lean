/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineConstant
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonResidualLine
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonResidualZero
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineSmooth
public import SquareFreeQuintic.Counting.Windows.Surfaces.CubicCommonWindow
public import SquareFreeQuintic.Counting.Windows.Surfaces.CubicProperPairWindow
public import SquareFreeQuintic.Counting.Windows.Surfaces.CubicSurfaceWindow
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import Mathlib.Tactic

/-! The strict mixed degree on the common-line branch. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 2600000 in
/-- A cubic with a common coordinate curve and all left triple degrees
at most two has mixed degree at least seven. At degree six the time
ratio is a unit at the common line's generic point, and vanishes at
the intersection with the residual line. -/
theorem cubicCommonMixedDegreeSeven (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i, X j})) :
    7 ≤ d 1 := by
  classical
  by_contra tooSmall
  have six : d 1 = 6 := by
    have bound := (cubicCommonLineSectionDegrees D full mixed three rows i j ne curve).2
    omega
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨_, _, _, cut, small⟩ := rows I
  obtain ⟨gen, _⟩ := cubicLeftProjectionImage D full mixed three I cut small
  obtain ⟨_, c, live, relation⟩ := cubicCommonPairSpan D full mixed three I cut small i j ne curve
  obtain ⟨e, curves, descents⟩ := cubicCommonLineOrbitDescents D i j ne curve
  obtain ⟨F, hom, irr, kernel, A, B, anz, bnz, plane⟩ :=
    cubicCommonPlaneResidualNonzero D full mixed three c live relation e curves descents rows
  have sections (k : Fin 5) := cubicCommonFixedEquationPlaneResidual D full mixed three c live relation
    e curves descents rows F hom irr kernel k
  have onLine (w : Fin 5 → ℂ) (zero₀ : w (e 0) = 0) (zero₁ : w (e 1) = 0)
      (onH : ∑ k, c k * w k = 0) : aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 := by
    rw [plane w zero₀ onH, zero₁, zero_mul, zero_mul]
  have smooth (w : Fin 5 → ℂ) (zero₀ : w (e 0) = 0) (zero₁ : w (e 1) = 0)
      (onH : ∑ k, c k * w k = 0) (nz : w ≠ 0) :
      ∃ v, aeval (cubicDualPoint w v ∘ cubicCommonPlaneCoordinates e) F ≠ 0 := by
    have onImage := (cubicCommonSpaceEquationAtPoint D e c (live _) relation F hom kernel w onH).mpr
      (onLine w zero₀ zero₁ onH)
    obtain ⟨v, _, hv⟩ := cubicCommonLineSmooth D full mixed three c live relation
      e curves descents rows F hom irr kernel 0 w nz onImage zero₀ zero₁
    exact ⟨v, hv⟩
  have charts := cubicCommonLineChartsOfNumbering D full mixed three gen c live relation e curves descents rows
  have known := (cubicCommonLineSectionLayersAt D full.2.2.2 e charts).2
  obtain ⟨C₀⟩ := charts 0
  obtain ⟨q, y, yp, right⟩ := cubicCommonLineRightRatios D C₀
  obtain ⟨z₀, value₀, unit₀⟩ := cubicCommonTimeRatioAtSixOnLine D full mixed six e known
    0 4 0 (by decide) C₀ q y yp right
  have actual : ∃ (C : CubicCommonLineChart D (cubicCommonRotation e 0)) (z : C.R),
      algebraMap C.R K z = cubicTimeRatio D (e 0) (e 4) ∧ IsUnit z :=
    ⟨C₀, z₀, value₀, unit₀ rfl⟩
  have rotation : cubicCommonRotation e 0 = e := by
    apply Equiv.ext
    intro k
    change e (0+k) = e k
    rw [zero_add]
  rw [rotation] at actual
  obtain ⟨C, z, value, unit⟩ := actual
  obtain ⟨s, scalar⟩ := cubicCommonTimeRatioConstantOnLine D full mixed six e known gen c live
    relation F hom kernel sections onLine smooth C z value
  let r := (Equiv.swap (2 : Fin 5) 4).trans e
  have r₀ : r 0 = e 0 := by
    simp [r, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4)]
  have r₁ : r 1 = e 1 := by
    simp [r, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 4)]
  have r₂ : r 2 = e 4 := by simp [r]
  have r₄ : r 4 = e 2 := by simp [r]
  obtain ⟨u, residual, support, parameterR, meeting⟩ :=
    cubicCommonResidualLineEvaluation e r r₀ r₁ r₂ r₄ c live F A B anz bnz plane
  obtain ⟨line, lineValues, parameter, derivative⟩ :=
    cubicCommonAffineLineEvaluation e r c live F hom 2 r₀ r₁ r₄ onLine smooth
  obtain ⟨chart⟩ := cubicCommonAffineChart D gen e c (live _) relation F hom kernel 2
  let R := CubicCommonPivotRing F 2
  let _ : IsDomain R := chart.domain
  let _ : Algebra R K := chart.fieldAlgebra
  let _ : IsScalarTower ℂ R K := chart.tower
  let _ : IsFractionRing R K := chart.fraction
  let x := cubicCommonPivotCoordinates e c F 2
  obtain ⟨xp, _, _, generates⟩ := cubicCommonPivotCoordinates_spec e c (live _) F 2
  have zero₀ : line (x (e 0)) = 0 := by
    rw [show x (e 0) = _ from rfl, lineValues, ← r₀]
    simp [cubicCommonLineCoordinates, cubicCommonSpaceLift]
  have zero₁ : line (x (e 1)) = 0 := by
    rw [show x (e 1) = _ from rfl, lineValues, ← r₁]
    simp [cubicCommonLineCoordinates, cubicCommonSpaceLift]
  obtain ⟨k, dk⟩ := derivative u
  obtain ⟨a, b, liveB, rep⟩ := cubicCommonTimeRatioAtSmoothPoint D full mixed six e known
    c live F sections 2 chart line zero₀ zero₁ parameter u k dk
  let ℓ := (Polynomial.aeval u).comp line
  let ρ := (Polynomial.aeval u).comp residual
  have evEq : ℓ.comp (aeval (R := ℂ) x) = ρ.comp (aeval (R := ℂ) x) := by
    apply MvPolynomial.algHom_ext
    intro i
    have pt := meeting i
    rw [← lineValues i] at pt
    simpa only [ℓ, ρ, AlgHom.comp_apply, aeval_X, Polynomial.coe_aeval_eq_eval, x] using pt.symm
  have agrees (t : R) : (line t).eval u = (residual t).eval u := by
    obtain ⟨P, rfl⟩ := generates t
    simpa only [ℓ, ρ, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun evEq P
  have liveR : residual b ≠ 0 := fun h => liveB (by rw [agrees, h, Polynomial.eval_zero])
  have vanish := cubicCommonTimeRatioZeroOnResidual D full mixed six e known x generates (e 2) xp
    chart.values residual support parameterR a b liveR rep
  have vanishes : (line a).eval u = 0 := by rw [agrees, vanish, Polynomial.eval_zero]
  let t := residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))
  have inv : Transcendental ℂ t := by
    have one : residue C.R (C.left (e 4)) = 1 := by rw [C.pivot, map_one]
    dsimp only [t]
    rw [r₂, r₄, one, one_div]
    exact fun h => C.parameter (IsAlgebraic.inv_iff.mp h)
  have restricted := cubicCommonLineFraction D e r c live F 2 chart r₀ r₁ r₄ line lineValues
    C z u inv a b liveB (value.trans rep)
  have denominator : Polynomial.aeval t (line b) ≠ 0 := fun h =>
    liveB (by rw [(transcendental_iff.mp inv) _ h, Polynomial.eval_zero])
  have polynomial : Polynomial.C s * line b = line a := by
    apply (transcendental_iff_injective.mp inv)
    rw [map_mul, Polynomial.aeval_C]
    exact (eq_div_iff denominator).mp (scalar.symm.trans restricted)
  have atIntersection := congrArg (Polynomial.eval u) polynomial
  rw [Polynomial.eval_mul, Polynomial.eval_C, vanishes] at atIntersection
  have zero : s = 0 := (mul_eq_zero.mp atIntersection).resolve_right liveB
  exact (unit.map (residue C.R)).ne_zero (by rw [scalar, zero, map_zero])

/-- The public common-coordinate-curve case of the middle-window
cubic classification satisfies the numerical model. -/
theorem middleCubicSurfaceCommonCurve (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0 < s → s ≤ 3 →
      ∀ P, ¬birationalSection D I P 1 s)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (i j : Fin 5) (ne : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i, X j})) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  rcases middleCubicSurfaceCommonCurveReduction D full mixed three noDirect rows i j ne curve with h | h
  · exact h
  · exact Or.inl ⟨three.ge, cubicCommonMixedDegreeSeven D full mixed three rows i j ne curve, h.2.1⟩

set_option maxHeartbeats 950000 in
/-- The actual projected equations give a middle-window model for every
cubic left projection after excluding the direct rows. -/
theorem middleCubicSurfaceAlternatives (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0 < s → s ≤ 3 →
      ∀ P, ¬birationalSection D I P 1 s) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  classical
  choose l s P lpos spos cut using fun I : Fin 3 ↪ Fin 5 => (pairedSectionExists D (Or.inl rfl) full I).2
  let q (I : Fin 3 ↪ Fin 5) := finrank (pairedField D I) K * s I
  have positive (I : Fin 3 ↪ Fin 5) : 0 < q I := by
    let _ : Module.Finite (pairedField D I) K := (pairedSectionExists D (Or.inl rfl) full I).1
    exact Nat.mul_pos Module.finrank_pos (spos I)
  by_cases big : ∃ I, 3 ≤ q I
  · obtain ⟨I, hI⟩ := big
    exact middleCubicSurfaceLargeOrUnit D full mixed three noDirect
      (Or.inl ⟨I, l I, s I, P I, cut I, hI⟩)
  have small (I : Fin 3 ↪ Fin 5) : q I ≤ 2 := by
    have upper : ¬3 ≤ q I := fun h => big ⟨I, h⟩
    omega
  have rows (I : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s ≤ 2 :=
    ⟨l I, s I, P I, cut I, small I⟩
  by_cases two : ∃ I, q I = 2
  · by_cases common : ∃ i j : Fin 5, i ≠ j ∧
        1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i, X j})
    · obtain ⟨i, j, ne, curve⟩ := common
      exact middleCubicSurfaceCommonCurve D full mixed three noDirect rows i j ne curve
    · obtain ⟨I, hI⟩ := two
      exact middleCubicSurfaceProperPairs D full mixed three noDirect rows
        ⟨I, l I, s I, P I, cut I, hI⟩ (fun i j ne => le_of_not_gt (fun h => common ⟨i, j, ne, h⟩))
  apply middleCubicSurfaceLargeOrUnit D full mixed three noDirect
  refine Or.inr (fun I => ⟨l I, s I, P I, cut I, ?_⟩)
  change q I = 1
  have low := positive I
  have high := small I
  have apart : q I ≠ 2 := fun h => two ⟨I, h⟩
  omega

end
end SquareFreeQuintic
