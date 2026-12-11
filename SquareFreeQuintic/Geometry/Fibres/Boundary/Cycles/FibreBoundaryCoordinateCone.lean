/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponents
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentCycle
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentCycle
import Mathlib.Tactic

/-! A single homogeneous prime for each complementary pair of coordinate supports. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private def deadCoordinates (S : Finset (Fin 5)) : Set (Fin 5 ⊕ Fin 5) :=
  {i | Sum.elim (fun j => j∉S) (fun j => j∈S) i}

/-- The global homogeneous prime of the coordinate product with base support S
and opposite support its complement. -/
def fibreBoundaryCoordinateCone (S : Finset (Fin 5)) : Ideal (BiPoly 5) :=
  Ideal.span (X '' {i : Fin 5 ⊕ Fin 5 | Sum.elim (fun j => j∉S) (fun j => j∈S) i})

private theorem variableMem (S : Finset (Fin 5)) (i : Fin 5 ⊕ Fin 5) :
    X i∈fibreBoundaryCoordinateCone S ↔ i∈deadCoordinates S := by
  classical
  change X i∈Ideal.span ((X : Fin 5 ⊕ Fin 5 → BiPoly 5) '' deadCoordinates S) ↔ _
  rw [span_X_image_eq_ker_aeval_ite_mem,RingHom.mem_ker,aeval_X]
  by_cases h : i∈deadCoordinates S <;> simp [h]

/-- The support is recovered from the cone itself, so different choices of
chart pivots cannot introduce duplicate vertex or line components. -/
theorem fibreBoundaryCoordinateConeInjective : Function.Injective fibreBoundaryCoordinateCone := by
  intro S T eqn
  ext i
  have iff' : X (.inl i)∈fibreBoundaryCoordinateCone S ↔ X (.inl i)∈fibreBoundaryCoordinateCone T := by rw [eqn]
  simpa only [variableMem,deadCoordinates,Set.mem_ofPred_eq,Sum.elim_inl,not_iff_not] using iff'

/-- On every chart meeting the support, the cone and affine coordinate
primes are recovered from each other. -/
theorem fibreBoundaryCoordinateConeChart (S : Finset (Fin 5)) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (hp : p∈S) (hq : q∉S) :
    let P := fibreBoundaryCoordinateCone S
    let Q := fibreBoundaryCoordinateProductPrime S p q idx
    P.IsPrime ∧ P.map (coneAffineDehom p q idx).toRingHom=Q ∧ coneAffineClosure p q idx Q=P := by
  classical
  intro P Q
  let δ := coneAffineDehom p q idx
  let pr : P.IsPrime := span_X_image_isPrime (deadCoordinates S)
  have hom : P.IsHomogeneous (coneDegreeSpace 5) := Ideal.homogeneous_span _ _ (by
    rintro _ ⟨i,_,rfl⟩; exact ⟨_,isWeightedHomogeneous_X ℂ coneBlockWeight i⟩)
  have lp : X (.inl p)∉P := fun h => (variableMem S _).mp h hp
  have rq : X (.inr q)∉P := fun h => hq ((variableMem S _).mp h)
  have chart : P.map δ.toRingHom=Q := by
    dsimp only [P,Q,fibreBoundaryCoordinateCone,fibreBoundaryCoordinateProductPrime]
    rw [Ideal.map_span,Set.image_image]
    apply congrArg Ideal.span
    ext F
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases i with i|i
      · change i∉S at hi
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠p from fun e => hi (e ▸ hp))
        exact ⟨idx (.inl j),by simpa [fibreBoundaryLiveLabel] using hi,by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock]⟩
      · change i∈S at hi
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠q from fun e => hq (e ▸ hi))
        exact ⟨idx (.inr j),by simpa [fibreBoundaryLiveLabel] using hi,by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock]⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j|j,rfl⟩ := idx.surjective i
      · exact ⟨.inl (p.succAbove j),by simpa [deadCoordinates,fibreBoundaryLiveLabel] using hi,
          by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock]⟩
      · exact ⟨.inr (q.succAbove j),by simpa [deadCoordinates,fibreBoundaryLiveLabel] using hi,
          by simp [δ,coneAffineDehom,fibreBoundaryAffineBlock]⟩
  exact ⟨pr,chart,chart ▸ (coneAffinePrimeRecovery P hom p q idx lp rq).2⟩

/-- Every contained complementary support yields the same minimal cone
component from any eligible chart. -/
theorem fibreBoundaryCoordinateConeMinimal {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (S : Finset (Fin 5)) (p q : Fin 5) (hp : p∈S) (hq : q∉S)
    (contains : fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S}) :
    let N := fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    fibreBoundaryCoordinateCone S∈N.minimalPrimes := by
  intro N
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have xp : x p≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords p).1; exact (D.unitCoords p).2
  have orient := side.imp (fun s => And.intro s.1 s.2.1) (fun s => And.intro s.1 s.2.1)
  have aff := ((fibreBoundaryCoordinateComponents D x d orient e surface p q idx).2 S hp hq contains).1
  rw [←fibreBoundaryIncidenceConeChart x p q idx xp D.θ d] at aff
  have hom := incidenceConeHom x D.θ (D.distinct.ne (by decide)) d h (side.imp And.right And.right)
  have closure := (fibreBoundaryCoordinateConeChart S p q idx hp hq).2.2
  rw [←closure]
  exact (coneAffineMinimalPrimes N hom p q idx).2 _ aff

end
end SquareFreeQuintic
