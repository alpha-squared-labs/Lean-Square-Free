/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCoordinateCone
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryInteriorEuler
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientRay
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentCycle
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCoordinateCone
import Mathlib.Tactic

/-! Identify every nonzero cubic contribution on the incidence cone by its global support. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ

/-- The distinct vertex and line supports contained in the base surface, each indexed once. -/
def fibreBoundaryConeSupports {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) : Finset (Finset (Fin 5)) := by
  classical
  exact univ.filter fun S => (S.card=1 ∨ S.card=2) ∧
    ∃ p∈S, ∃ q : Fin 5, q∉S ∧ fibreBoundaryContainsAt x p {k : Fin 4 | p.succAbove k∉S}

private theorem closureVariables (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) (i : Fin 5) :
    let P := coneAffineClosure p q idx Q
    (X (.inl i)∈P ↔ fibreBoundaryAffineBlock p (idx ∘ Sum.inl) i∈Q) ∧
    (X (.inr i)∈P ↔ fibreBoundaryAffineBlock q (idx ∘ Sum.inr) i∈Q) := by
  have dl : bidegree (X (.inl i) : BiPoly 5) 1 0 := (bidegree_iff_coneWeight _).mpr (isWeightedHomogeneous_X ℂ coneBlockWeight _)
  have dr : bidegree (X (.inr i) : BiPoly 5) 0 1 := (bidegree_iff_coneWeight _).mpr (isWeightedHomogeneous_X ℂ coneBlockWeight _)
  simpa [coneAffineDehom] using And.intro (closureDegreeMem p q idx Q dl) (closureDegreeMem p q idx Q dr)

private theorem chartLow {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (θ : Fin 5 → ℂ)
    (d : ℕ) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime]
    (sub : fibreBoundaryAffineIncidenceIdeal x θ p q d idx ≤ Q) (A B : ℕ) (ha : 0<A) (hb : 0<B)
    (low : affineDimension Q<3) :
    fibreBoundaryConeRayDegree A B ⟨coneAffineClosure p q idx Q,coneAffineClosurePrime p q idx Q⟩=0 := by
  obtain ⟨H,deg,_,_,limit⟩ := fibreBoundaryChartRayPolynomial x θ d p q idx Q sub A B ha hb
  have eqn := (limit low.le).limUnder_eq
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg ▸ low),Rat.cast_zero] at eqn
  exact eqn

/-- In a surface projection, a minimal component with nonzero cubic coefficient is the scaled
branch or a coordinate product over a contained vertex or line. -/
theorem fibreBoundaryConeContributors {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x z : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) (surface : projectedDegree x 2 e)
    (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let N := fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    ∀ P∈coneMinimalComponents N, fibreBoundaryConeRayDegree A B P≠0 →
      P.asIdeal=RingHom.ker (coneScaleEval x z) ∨ ∃ S∈fibreBoundaryConeSupports x, P.asIdeal=fibreBoundaryCoordinateCone S := by
  classical
  intro N P mem nz
  let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have orient := side.imp (fun s => And.intro s.1 s.2.2) (fun s => And.intro s.1 s.2.2)
  have base := orient.imp (fun s => And.intro s.1 s.2.1) (fun s => And.intro s.1 s.2.1)
  have units (i) : x i≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords i).1; exact (D.unitCoords i).2
  have minP : P.asIdeal∈N.minimalPrimes := by simpa [coneMinimalComponents] using mem
  have nh := incidenceConeHom x D.θ (D.distinct.ne (by decide)) d h (orient.imp And.right And.right)
  have ph := minimalHomogeneous nh minP
  have live : (∃ i,X (.inl i)∉P.asIdeal) ∧ (∃ i,X (.inr i)∉P.asIdeal) := by
    by_contra bad
    have dead : (∀ i,X (.inl i)∈P.asIdeal) ∨ (∀ i,X (.inr i)∈P.asIdeal) := by simpa only [not_and_or,not_exists,not_not] using bad
    apply nz
    apply Filter.Tendsto.limUnder_eq
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←Nat.cast_mul,←Nat.cast_mul,zeroBlockPiece (Nat.mul_pos hn ha) (Nat.mul_pos hn hb) dead,zero_div]
  have chart (p q : Fin 5) (lp : X (.inl p)∉P.asIdeal) (rq : X (.inr q)∉P.asIdeal) :
      ∃ (Q : Ideal A₈) (_ : Q.IsPrime), coneAffineClosure p q idx Q=P.asIdeal ∧
      fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx≤Q ∧ 3≤affineDimension Q := by
    let Q := P.asIdeal.map (coneAffineDehom p q idx).toRingHom
    obtain ⟨pr,recov⟩ := coneAffinePrimeRecovery P.asIdeal ph p q idx lp rq
    let _ : Q.IsPrime := pr
    have eqP : (⟨coneAffineClosure p q idx Q,coneAffineClosurePrime p q idx Q⟩ : PrimeSpectrum (BiPoly 5))=P := PrimeSpectrum.ext recov
    have sub : fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx≤Q := by
      rw [←fibreBoundaryIncidenceConeChart x p q idx (units p) D.θ d]; exact Ideal.map_mono minP.le
    exact ⟨Q,pr,recov,sub,le_of_not_gt (fun low => nz (eqP ▸ chartLow x D.θ d p q idx Q sub A B ha hb low))⟩
  by_cases boundary : ∃ i,X (.inl i)∈P.asIdeal ∨ X (.inr i)∈P.asIdeal
  · obtain ⟨⟨p,lp⟩,⟨q,rq⟩⟩ := live
    obtain ⟨Q,pr,recov,sub,high⟩ := chart p q lp rq
    let _ := pr
    obtain ⟨i,zero⟩ := boundary
    rw [←recov] at zero
    have dead := zero.imp (closureVariables p q idx Q i).1.mp (closureVariables p q idx Q i).2.mp
    obtain ⟨S,hp,hq,size,contained,same⟩ := (fibreBoundaryCoordinateComponents D x d base e surface p q idx).1 Q sub high ⟨i,dead⟩
    refine Or.inr ⟨S,mem_filter.mpr ⟨mem_univ _,size,p,hp,q,hq,contained⟩,?_⟩
    rw [←recov,same]
    exact (fibreBoundaryCoordinateConeChart S p q idx hp hq).2.2
  · push Not at boundary
    obtain ⟨Q,pr,recov,sub,high⟩ := chart 0 0 (boundary 0).1 (boundary 0).2
    let _ := pr
    have torus (i) : fibreBoundaryAffineBlock 0 (idx ∘ Sum.inl) i∉Q := fun bad =>
      (boundary i).1 (recov ▸ (closureVariables 0 0 idx Q i).1.mpr bad)
    have same := fibreBoundaryInteriorComponent D x z d h idx e side surface dim Q sub high torus
    have unit : x 0=1 ∧ z 0=1 := by rcases side with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩; exact D.normalized; exact D.normalized.symm
    rw [←recov,same]
    left
    exact coneAffineScaledPoint x z 0 0 idx (fibreBoundaryBranchAffineEvaluation x z idx) 1 1 one_ne_zero one_ne_zero
      (fun i => by induction i using Fin.cases <;> simp [fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,unit.1])
      (fun i => by induction i using Fin.cases <;> simp [fibreBoundaryAffineBlock,fibreBoundaryBranchAffineEvaluation,unit.2])

end
end SquareFreeQuintic
