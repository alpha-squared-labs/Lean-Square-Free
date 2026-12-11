/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineEuler
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryConeChart
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler

/-! The signed coefficient of the actual three incidence equations on the affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- At any chart prime the coefficient on the cone can be computed from the
original base ideal and the three dehomogenized rows, with the base block first. -/
theorem fibreBoundaryChartEuler {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (θ : Fin 5 → ℂ) (d h : ℕ) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (xp : x p≠0)
    (Q : PrimeSpectrum (MvPolynomial (Fin 8) ℂ)) :
    let δ := (coneAffineDehom p q idx).toRingHom
    let f := fibreBoundaryConeRelation θ d h
    let J := fibreBoundaryProductCone x⊔Ideal.span {f 2}
    let P : PrimeSpectrum (BiPoly 5) := ⟨coneAffineClosure p q idx Q.asIdeal,coneAffineClosurePrime p q idx Q.asIdeal⟩
    let base := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (rename (idx ∘ Sum.inl)).toRingHom
    conePairLocalEuler J (f 3) (f 4) P = conePairLocalEuler (base⊔Ideal.span {δ (f 2)}) (δ (f 3)) (δ (f 4)) Q := by
  intro δ f J P base
  have deg (i : Fin 5) : bidegree (f i) d h := (bidegree_iff_coneWeight _).mpr (relationDegree θ d h i)
  have hom : J.IsHomogeneous (coneDegreeSpace 5) := (fibreBoundaryProductConePieces x).2.1.sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,relationDegree θ d h 2⟩))
  have eqn := coneAffineLocalEuler p q idx Q J hom (deg 3) (deg 4)
  simpa only [J,Ideal.map_sup,fibreBoundaryProductConeChart x p q idx xp,Ideal.map_span,Set.image_singleton] using eqn

end
end SquareFreeQuintic
