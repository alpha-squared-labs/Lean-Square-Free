/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCurveBudget
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicHyperplanes
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! Pairwise coordinate sections on the nondegenerate cubic image. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On either nondegenerate cubic image of a descended branch, a prime containing
two distinct coordinate equations has affine cone dimension at most one. -/
theorem minimalCubicNoCommonCurve {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (side : x=D.a ∨ x=D.b) (ind : LinearIndependent ℂ x)
    (deg : projectedDegree x 2 3) (i j : Fin 5) (apart : i≠j)
    (P : Ideal A₅) [P.IsPrime] (sub : fibreCentreSurfaceIdeal x≤P)
    (hi : X i∈P) (hj : X j∈P) : affineDimension P≤1 := by
  let I := fibreCentreSurfaceIdeal x
  have one : x 0=1 := side.elim (fun h => h ▸ D.normalized.1) (fun h => h ▸ D.normalized.2)
  have live : X i∉I := fun h => ind.ne_zero i
    (by simpa using (fibreCentreSurfaceEquation x _ (isHomogeneous_X ..)).mp h)
  have strict : I<P := lt_of_le_of_ne sub (fun h => live (h ▸ hi))
  have dim := (fibreCentreProjectedConeDegree x one 3 (by decide) deg).1
  have bound := affineDimension_lt_of_lt I P strict (h := 2) dim
  by_contra! bad
  obtain ⟨p,nz,hyper⟩ := minimalCubicTwoLineHyperplanes x (minimalCubicSurface x one ind deg)
  apply nz
  funext k
  obtain ⟨U,W,diff,du,dw,su,sw,hu,hw⟩ :=
    minimalCubicCommonCurveLines D x side ind deg P sub (by omega) i j apart hi hj k
  exact hyper (LinearMap.proj k) U W diff du dw su sw (fun z hz => hu z hz) (fun z hz => hw z hz)

/-- The full section ideal of the two coordinate hyperplanes on the actual
cubic cone has dimension at most one, so the projective intersection has no curve. -/
theorem minimalCubicPairSectionDimension {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (side : x=D.a ∨ x=D.b) (ind : LinearIndependent ℂ x)
    (deg : projectedDegree x 2 3) (i j : Fin 5) (apart : i≠j) :
    affineDimension (fibreCentreSurfaceIdeal x⊔Ideal.span {X i,X j})≤1 := by
  classical
  let I := fibreCentreSurfaceIdeal x
  let H := I⊔Ideal.span {X i,X j}
  have hom : H.IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := ((graded I).mp (fibreCentreSurfaceHomogeneous x)).sup
    (Ideal.homogeneous_span _ _ (by rintro _ (rfl|⟨rfl⟩) <;> exact ⟨1,isHomogeneous_X ..⟩))
  have proper : H≠⊤ := by
    let φ := (aeval (0 : V) : A₅ →ₐ[ℂ] ℂ).toRingHom
    have le : H≤RingHom.ker φ := sup_le (originOnCone I (fibreCentreSurfaceHomogeneous x))
      (Ideal.span_le.mpr (by rintro _ (rfl|⟨rfl⟩) <;> simp [RingHom.mem_ker,φ]))
    exact ne_top_of_le_ne_top (RingHom.ker_isPrime φ).ne_top le
  change affineDimension H≤1
  by_contra! big
  let h := affineDimension H-1
  have dim : affineDimension H=h+1 := by dsimp [h]; omega
  obtain ⟨T,top,_,sum⟩ := fibreCentreDegreeAssociativity H ((graded H).mpr hom) dim
  obtain ⟨q,hq⟩ : T.Nonempty := by
    by_contra! empty
    have positive := one_le_affineDegree H proper
    rw [empty,Finset.sum_empty] at sum
    linarith
  obtain ⟨le,dq⟩ := (top q).mp hq
  have hit (k : Fin 5) (hk : X k∈({X i,X j} : Set A₅)) : X k∈q.asIdeal :=
    ((le_sup_right : Ideal.span {X i,X j}≤H).trans le) (Ideal.subset_span hk)
  have bound := minimalCubicNoCommonCurve D x side ind deg i j apart q.asIdeal
    (le_sup_left.trans le) (hit i (by simp)) (hit j (by simp))
  omega

end
end SquareFreeQuintic
