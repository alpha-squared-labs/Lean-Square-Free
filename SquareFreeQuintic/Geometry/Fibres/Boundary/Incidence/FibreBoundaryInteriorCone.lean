/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentCycle
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineLengths
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryInteriorComponent
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentCycle
import Mathlib.Tactic

/-! The original branch as a generically reduced minimal component of the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem minimalOfLocalMaximal {R : Type*} [CommRing R] (I P : Ideal R) [P.IsPrime] (sub : I≤P)
    (eqn : I.map (algebraMap R (Localization.AtPrime P))=maximalIdeal (Localization.AtPrime P)) : P∈I.minimalPrimes := by
  refine ⟨⟨inferInstance,sub⟩,?_⟩
  rintro Q ⟨pr,IQ⟩ QP f hf
  have mem := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) hf
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal P,←eqn,IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at mem
  obtain ⟨s,hs,prod⟩ := mem
  exact (pr.mem_or_mem (IQ prod)).resolve_left (fun h => hs (QP h))

/-- For either projection with positive relative transcendence degree, the scaled
branch kernel is a minimal prime of the original cone, and its generic quotient has length one. -/
theorem fibreBoundaryInteriorConeMultiplicity {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h : ℕ) (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) :
    let N := fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    let P := RingHom.ker (coneScaleEval x z)
    P∈N.minimalPrimes ∧ coneLocalQuotientLength N ⟨P,RingHom.ker_isPrime _⟩=1 := by
  intro N P
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let E := fibreBoundaryBranchAffineEvaluation x z idx
  let Q := RingHom.ker E.toRingHom
  let _ : Q.IsPrime := RingHom.ker_isPrime _
  have units : x 0=1 ∧ z 0=1 := by
    rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩; exact D.normalized; exact D.normalized.symm
  have equ := coneAffineScaledPoint x z 0 0 idx E 1 1 one_ne_zero one_ne_zero
    (fun i => by induction i using Fin.cases <;> simp [E,fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,units.1])
    (fun i => by induction i using Fin.cases <;> simp [E,fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,units.2])
  change coneAffineClosure 0 0 idx Q=P at equ
  have hom := incidenceConeHom x D.θ (D.distinct.ne (by decide)) d h (side.imp (fun s => s.2.2) (fun s => s.2.2))
  have chart := fibreBoundaryIncidenceConeChart x 0 0 idx (units.1 ▸ one_ne_zero) D.θ d
  obtain ⟨_,sub,mx,length⟩ := fibreBoundaryInteriorMultiplicity D x z d h idx side dim
  have minQ := minimalOfLocalMaximal _ Q sub mx
  rw [←chart] at minQ
  have mc := (coneAffineMinimalPrimes N hom 0 0 idx).2 Q minQ
  rw [equ] at mc
  refine ⟨mc,?_⟩
  have len := coneAffineQuotientLength 0 0 idx ⟨Q,inferInstance⟩ N hom
  have pp : (⟨coneAffineClosure 0 0 idx Q,coneAffineClosurePrime 0 0 idx Q⟩ : PrimeSpectrum (BiPoly 5))=⟨P,RingHom.ker_isPrime _⟩ :=
    PrimeSpectrum.ext equ
  change coneLocalQuotientLength N _=coneLocalQuotientLength (N.map _) _ at len
  rw [pp,chart] at len
  exact len.trans length

end
end SquareFreeQuintic
