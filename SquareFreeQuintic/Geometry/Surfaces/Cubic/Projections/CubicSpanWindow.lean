/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCommonCurves

/-! The nondegenerate cubic image deduced from the intersection hypotheses. -/

@[expose] public section
namespace SquareFreeQuintic
open Module Submodule MvPolynomial OAI.QuarticPowerFree
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

/-- When `H² = 3` and every triple has `k_I * s_I = 1`, the complete left
projection is birational and its cubic image spans projective four-space. -/
theorem cubicSpanWindowImage (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    blockField D.a=⊤ ∧ projectedDegree D.a 2 3 ∧ LinearIndependent ℂ D.a := by
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨_,_,P,cut,q⟩ := unit I
  have gen := (cubicSpanTripleField D full I cut q).2
  have deg := three ▸ cubicSpanBirationalDegree D full mixed gen
  have lower := cubicSpanNotPlane D full deg
  have ne := cubicSpanNotThreeSpace D full (fun I _ => unit I)
  refine ⟨gen,deg,linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  change 5≤finrank ℂ (span ℂ (Set.range D.a)); omega

/-- Both the scroll-or-cone chart and the pairwise coordinate-section bound
are now available from the window intersection hypotheses themselves. -/
theorem cubicSpanWindowSections (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    minimalCubicChart D.a ∧ ∀ i j : Fin 5,i≠j →
      affineDimension (fibreCentreSurfaceIdeal D.a⊔Ideal.span {X i,X j})≤1 := by
  obtain ⟨_,deg,ind⟩ := cubicSpanWindowImage D full mixed three unit
  exact ⟨minimalCubicSurface D.a D.normalized.1 ind deg,
    minimalCubicPairSectionDimension D D.a (Or.inl rfl) ind deg⟩

end
end SquareFreeQuintic
