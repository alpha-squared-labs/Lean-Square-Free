/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricRightProjectionDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricFixedLine
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! The unit fixed contributions on the actual time-member cycle. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

set_option maxHeartbeats 1000000 in
open Classical in
/-- When the fixed left contribution is one in a coordinate cut, the
general time member has a unique component of positive left degree in
that cut. Its left degree and generic length both equal one, its
left image spans a line, and its right image is the corresponding vertex. -/
theorem quadricTimeSingleFixedComponent {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad, ∀ i : Fin 5,
      branchTimeCoordinateLeft D z i = 1 →
      let J := branchTimeSectionIdeal D z
      ∃ p ∈ coneMinimalComponents J,
        (coneLocalQuotientLength J p).toNat = 1 ∧ (coneLinearDegrees p.asIdeal).1 = 1 ∧
        branchTimeBase D ≤ p.asIdeal ∧
        (∀ j, X (.inl j) ∈ p.asIdeal ↔ j = i) ∧ (∀ j, X (.inr j) ∈ p.asIdeal ↔ j ≠ i) ∧
        (let E := FractionRing (BiPoly 5 ⧸ p.asIdeal)
         let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ p.asIdeal) E).comp
           (Ideal.Quotient.mkₐ ℂ p.asIdeal)
         Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j : Fin 5 => ev (X (.inl j))))) = 2) ∧
        ∀ q ∈ coneMinimalComponents J,
          X (.inl i) ∈ q.asIdeal → 0 < (coneLinearDegrees q.asIdeal).1 → q = p := by
  obtain ⟨bad,finite,generic⟩ := branchTimeCoordinateGeneric D full.2.2.2
  refine ⟨bad,finite,fun z hz i hc => ?_⟩
  let J := branchTimeSectionIdeal D z
  let T := coneMinimalComponents J
  let S := T.filter fun p => X (.inl i) ∈ p.asIdeal
  let w (p : PrimeSpectrum (BiPoly 5)) :=
    (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
  have sum : ∑ p ∈ S,w p = 1 := hc
  have hJ : J.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
      (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  obtain ⟨p,hp,hw⟩ := exists_ne_zero_of_sum_ne_zero (fun zero => one_ne_zero (sum.symm.trans zero))
  have limit := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hp
  have once : w p = 1 := by rw [sum] at limit; omega
  have hlen : (coneLocalQuotientLength J p).toNat = 1 := Nat.eq_one_of_dvd_one ⟨_,once.symm⟩
  have hdeg : (coneLinearDegrees p.asIdeal).1 = 1 := by simpa only [w,hlen,one_mul] using once
  obtain ⟨ht,xi⟩ := mem_filter.mp hp
  have base : branchTimeBase D ≤ p.asIdeal := (generic z hz i).2.1 p ht xi
  have hmin : p.asIdeal ∈ J.minimalPrimes := by simpa [T,coneMinimalComponents] using ht
  have linear := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 (branchTimeSection D.θ z)
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  obtain ⟨M,N,bound⟩ := coneLinearHilbertBound linear
  have hom := minimalHomogeneous hJ hmin
  have primeLinear := conePrimeLinearHilbertOfBound p.asIdeal hom M N
    (fun n hn => (dimensionAntitone hmin.le (n,n)).trans (bound n hn))
  obtain ⟨k,left,right⟩ := quadricTimeBasePositiveLeftSupport D full degree p.asIdeal hom base
    primeLinear (by rw [hdeg]; exact one_pos)
  have ik := (left i).mp xi
  have left' (j : Fin 5) : X (.inl j) ∈ p.asIdeal ↔ j=i := (left j).trans (by rw [ik])
  have right' (j : Fin 5) : X (.inr j) ∈ p.asIdeal ↔ j≠i := (right j).trans (by rw [ik])
  have line := quadricFixedComponentProjectedLine p.asIdeal hom (hdeg ▸ primeLinear)
    i (i+1) (by simp) left' right'
  refine ⟨p,ht,hlen,hdeg,base,left',right',line,fun q hq xq dq => ?_⟩
  by_contra distinct
  have qs : q ∈ S := mem_filter.mpr ⟨hq,xq⟩
  have minimum : q.asIdeal ∈ J.minimalPrimes := by simpa [T,coneMinimalComponents] using hq
  obtain ⟨_,_,_,length⟩ := coneMinimalPrimeFactors J hJ
  have finiteQ : coneLocalQuotientLength J q ≠ ⊤ := by rw [length q minimum]; exact ENat.natCast_ne_top _
  have positive : 0 < coneLocalQuotientLength J q := localPositive q minimum.le
  have product : 0 < w q := Nat.mul_pos (ENat.toNat_pos positive.ne' finiteQ) dq
  have pair : ({q,p} : Finset (PrimeSpectrum (BiPoly 5))) ⊆ S := by simp [insert_subset_iff,qs,hp]
  have budget := sum_le_sum_of_subset_of_nonneg pair (f := w) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair distinct,once,sum] at budget
  omega

end
end SquareFreeQuintic
