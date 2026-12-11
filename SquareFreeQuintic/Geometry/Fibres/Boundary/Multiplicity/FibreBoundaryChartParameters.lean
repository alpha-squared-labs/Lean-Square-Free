/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryEulerComparison
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler
import Mathlib.Tactic

/-! Local Euler coefficient of a contained vertex or line in either projection of the actual branch. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The signed coefficient of a contained coordinate component equals the Koszul
Euler characteristic of the original three incidence equations on any chart
meeting that component. Both choices of the base block use their actual rows. -/
theorem fibreBoundaryCoordinateChartEuler {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (hp : p∈S) (hq : q∉S) (contains : fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S}) :
    let δ := (coneAffineDehom p q idx).toRingHom
    let f := fibreBoundaryConeRelation D.θ d h
    let v : Fin 3 → BiPoly 5 := ![f 2,f 3,f 4]
    let I := fibreBoundaryProductCone x
    let J := I⊔Ideal.span {f 2}
    let B := (RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom).map (MvPolynomial.rename (idx ∘ Sum.inl)).toRingHom
    let Q : PrimeSpectrum (MvPolynomial (Fin 8) ℂ) := ⟨fibreBoundaryCoordinateProductPrime S p q idx,MvPolynomial.span_X_image_isPrime _⟩
    conePairLocalEuler J (f 3) (f 4) (fibreBoundarySupportPoint S) = fibreBoundaryLocalKoszulEuler B (δ ∘ v) Q := by
  intro δ f v I J B Q
  let P := fibreBoundarySupportPoint S
  have orientation := side.imp And.right And.right
  have x₂ : x 2≠0 := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    exact (D.unitCoords 2).1
    exact (D.unitCoords 2).2
  obtain ⟨prime,hom,_⟩ := fibreBoundaryProductConePieces x
  have regular : I.colon {f 2}=I := le_antisymm (fun a ha =>
    (prime.mem_or_mem (Submodule.mem_colon_singleton.mp ha)).resolve_right (firstRegular x x₂ D.θ d h orientation)) Ideal.le_colon
  have homJ : J.IsHomogeneous (coneDegreeSpace 5) := hom.sup (Ideal.homogeneous_span _ _ (by
    rintro _ ⟨rfl⟩
    exact ⟨_,relationDegree ..⟩))
  have minP := fibreBoundaryCoordinateConeMinimal D x d h e side surface S p q hp hq contains
  rw [fibreBoundaryConeRelationIdeal D.θ (D.distinct.ne (by decide)) d h orientation] at minP
  have minimal : P.asIdeal∈((J⊔Ideal.span {f 3})⊔Ideal.span {f 4}).minimalPrimes := by
    change fibreBoundaryCoordinateCone S∈((J⊔Ideal.span {f 3})⊔Ideal.span {f 4}).minimalPrimes
    simpa only [J,I,f,sup_assoc] using minP
  obtain ⟨_,finK,finB,_⟩ := conePairLocalLengthsFinite J homJ (relationDegree D.θ d h 3) (relationDegree D.θ d h 4) P minimal
  exact (fibreBoundaryLocalEulerComparison I (f 2) (f 3) (f 4) P regular finK finB).trans
    (fibreBoundarySupportChartKoszul D x d h e side surface S p q idx hp hq contains).2

end
end SquareFreeQuintic
