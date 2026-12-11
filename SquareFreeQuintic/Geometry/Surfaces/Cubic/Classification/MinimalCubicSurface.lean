/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicNonvertex
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicHilbert

/-! The extremal cubic surface over an arbitrary ambient extension. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The cubic surface case of the classification of varieties of minimal
degree of Eisenbud, Green, Hulek and Popescu. The conclusion gives the
generic charts of `S(1,2)` and the cone over the twisted cubic up to
an invertible complex projective change of coordinates. -/
theorem minimalCubicSurface (x : Fin 5 → K) (hx : x 0 = 1)
    (hn : LinearIndependent ℂ x) (hd : projectedDegree x 2 3) :
    ∃ M : Matrix (Fin 5) (Fin 5) ℂ, M.det ≠ 0 ∧ ∃ t u z : K, z ≠ 0 ∧
      let y := fun i => ∑ j, algebraMap ℂ K (M i j) * x j
      (y = fun i => z * ![1,t,u,u*t,u*t^2] i) ∨
      (y = fun i => z * ![1,t,t^2,t^3,u] i) := by
  apply minimalCubicChartFromSmall x hx hn hd
  intro L _ _ y one ind deg _
  obtain ⟨G,live,centres⟩ := minimalCubicNonvertexOpen y one ind deg
  obtain ⟨P,Q,hP,hQ,pair,vP,vQ⟩ := minimalCubicQuadricsAtCentres y ind G live fun o ho act => by
    obtain ⟨pivot,witness⟩ := centres o ho act
    exact minimalCubicInnerQuadric y one ind deg o ho pivot witness
  exact minimalCubicChartOfTwoQuadrics y one ind deg P Q hP hQ pair vP vQ

end
end SquareFreeQuintic
