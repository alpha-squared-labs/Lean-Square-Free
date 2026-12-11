/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryChartHilbert
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidenceDimension
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeCycle
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryConeEuler
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientRay
import Mathlib.Tactic

/-! Cubic limits of all minimal components of the actual three-cut incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem incidenceConeHom {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (θ : Fin 5 → ℂ) (distinct : θ 1≠θ 0) (d h : ℕ) (side : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2)) :
    (fibreBoundaryProductCone x ⊔ fibreBoundaryIncidenceAt θ (fun i => (X (.inl i) : BiPoly 5))
      (fun i => X (.inr i)) d).IsHomogeneous (coneDegreeSpace 5) := by
  have spanHom (i : Fin 5) : (Ideal.span {fibreBoundaryConeRelation θ d h i}).IsHomogeneous (coneDegreeSpace 5) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,relationDegree θ d h i⟩)
  rw [fibreBoundaryConeRelationIdeal θ distinct d h side]
  exact (fibreBoundaryProductConePieces x).2.1.sup (((spanHom 2).sup (spanHom 3)).sup (spanHom 4))

/-- The cubic coefficient of the ordinary ray of a minimal component in the base-first order. -/
def fibreBoundaryConeRayDegree (A B : ℕ) (P : PrimeSpectrum (BiPoly 5)) : ℝ :=
  limUnder atTop (fun n : ℕ => conePieceDimension P.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3)

/-- For a surface projection of the original branch every component has a cubic limit.
Components containing an entire coordinate block have zero pieces in positive bidegrees. -/
theorem fibreBoundaryConeComponentLimits {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let N := fibreBoundaryProductCone x⊔fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    ∀ P∈coneMinimalComponents N, Tendsto (fun n : ℕ => conePieceDimension P.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^3)
      atTop (𝓝 (fibreBoundaryConeRayDegree A B P)) := by
  classical
  intro N P mem
  apply tendsto_nhds_limUnder
  have orient := side.imp And.right And.right
  have base : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1) := side.imp (fun s => ⟨s.1,s.2.1⟩) (fun s => ⟨s.1,s.2.1⟩)
  have units (i) : x i≠0 := by rcases base with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords i).1; exact (D.unitCoords i).2
  have minP : P.asIdeal∈N.minimalPrimes := by simpa [coneMinimalComponents] using mem
  by_cases live : (∃ p, X (.inl p) ∉ P.asIdeal) ∧ (∃ q, X (.inr q) ∉ P.asIdeal)
  · obtain ⟨⟨p,lp⟩,⟨q,rq⟩⟩ := live
    let idx : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
    let Q := P.asIdeal.map (coneAffineDehom p q idx).toRingHom
    have hh := incidenceConeHom x D.θ (D.distinct.ne (by decide)) d h orient
    obtain ⟨pr,recov⟩ := coneAffinePrimeRecovery P.asIdeal (minimalHomogeneous hh minP) p q idx lp rq
    let _ : Q.IsPrime := pr
    have lies : fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx≤Q := by
      rw [←fibreBoundaryIncidenceConeChart x p q idx (units p) D.θ d]
      exact Ideal.map_mono minP.le
    obtain ⟨H,_,_,_,lim⟩ := fibreBoundaryChartRayPolynomial x D.θ d p q idx Q lies A B ha hb
    exact ⟨_,recov ▸ (lim (fibreBoundaryAffineIncidenceDimension D x d base e surface p q idx Q lies).1)⟩
  · have dead : (∀ i,X (.inl i)∈P.asIdeal) ∨ (∀ i,X (.inr i)∈P.asIdeal) := by
      simpa only [not_and_or,not_exists,not_not] using live
    refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←Nat.cast_mul,←Nat.cast_mul,zeroBlockPiece (Nat.mul_pos hn ha) (Nat.mul_pos hn hb) dead,zero_div]

/-- The three cuts have the signed component sum on every positive integral ray,
with no component-limit hypotheses. -/
theorem fibreBoundarySurfaceConeCycle {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (d h e : ℕ) (side : (x=D.a ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ d=1 ∧ h=2))
    (surface : projectedDegree x 2 e) (A B : ℕ) (ha : 0<A) (hb : 0<B) :
    let I := fibreBoundaryProductCone x
    let f := fibreBoundaryConeRelation D.θ d h
    let J := I⊔Ideal.span {f 2}
    let N := I⊔fibreBoundaryIncidenceAt D.θ (fun i => (X (.inl i) : BiPoly 5)) (fun i => X (.inr i)) d
    Tendsto (fun n : ℕ => coneCutDifference (fibreBoundaryShiftedProduct x (n*A) (n*B))
      [(d,h),(d,h),(d,h)] 0 0/(n:ℝ)^3) atTop
      (𝓝 (∑ p ∈ coneMinimalComponents N,(conePairLocalEuler J (f 3) (f 4) p : ℝ)*fibreBoundaryConeRayDegree A B p)) := by
  have nx : x 2≠0 := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩; exact (D.unitCoords 2).1; exact (D.unitCoords 2).2
  exact fibreBoundaryConeCycle x nx D.θ (D.distinct.ne (by decide)) d h (side.imp And.right And.right) A B ha hb _
    (fibreBoundaryConeComponentLimits D x d h e side surface A B ha hb)

end
end SquareFreeQuintic
