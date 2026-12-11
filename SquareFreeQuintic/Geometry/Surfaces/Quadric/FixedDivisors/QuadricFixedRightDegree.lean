/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricFixedLeftDegree
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import Mathlib.Tactic

/-! The fixed part paid by the omitted coordinates of a right projection. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem timeOmittedCoordinatesCount (I : Fin 3 ↪ Fin 5) :
    (univ \ univ.image I).card = 2 := by
  classical
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ I.injective]
  simp

set_option maxHeartbeats 1400000 in
open Classical in
/-- Every nonzero right hyperplane supported on a retained triple pays
the left degree of the fixed time components over the two omitted
coordinates. The other term is the actual right section's cycle
outside the right base locus. This is the fixed contribution. -/
theorem branchRightSectionFixedContribution {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) (oneZero : branchSectionAtMostOneLeftZero D)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ q : Fin 5, branchTimeCoordinateLeft D z q = c) ∧
      ∀ (I : Fin 3 ↪ Fin 5) (g : BiPoly 5),
        g ∈ coneDegreeSpace 5 (0,1) → coneScaleEval D.a D.b g ≠ 0 →
        let B := Ideal.span (Set.range fun i : Fin 3 => (X (.inr (I i)) : BiPoly 5))
        g ∈ B →
        let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {g}
        let moving := ∑ p ∈ coneMinimalComponents J with ¬B ≤ p.asIdeal,
          (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
        2*c+moving ≤ d 1 := by
  obtain ⟨bad,c,fin,fixed⟩ := branchTimeFixedAndMovingDegrees D full oneZero mixed endPoint
  obtain ⟨other,finite,generic⟩ := branchTimeCoordinateGeneric D full.2.2.2
  refine ⟨bad∪other,c,fin.union finite,fun z hz => ?_⟩
  have eqc := (fixed z (fun h => hz (Or.inl h))).1
  have gen := generic z (fun h => hz (Or.inr h))
  refine ⟨eqc,?_⟩
  intro I g grade live B supported J moving
  let A := RingHom.ker (coneScaleEval D.a D.b)
  let _ : A.IsPrime := RingHom.ker_isPrime _
  let W : Finset (Fin 5) := univ \ univ.image I
  let Q := branchTimeSectionIdeal D z
  let T := coneMinimalComponents Q
  let V := coneMinimalComponents J
  let e (p : PrimeSpectrum (BiPoly 5)) := (coneLinearDegrees p.asIdeal).1
  let a (p : PrimeSpectrum (BiPoly 5)) := (coneLocalQuotientLength Q p).toNat * e p
  let b (p : PrimeSpectrum (BiPoly 5)) := (coneLocalQuotientLength J p).toNat * e p
  let S := T.filter (fun p => 0<e p ∧ ∃ q ∈ W, X (.inl q) ∈ p.asIdeal)
  let R := V.filter (fun p => B ≤ p.asIdeal)
  have hq : Q.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
      (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  have qlin := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 _
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  obtain ⟨M,N,bound⟩ := coneLinearHilbertBound qlin
  have support (p : PrimeSpectrum (BiPoly 5)) (hp : p∈T)
      (positive : 0<e p) (q : Fin 5) (van : X (.inl q) ∈ p.asIdeal) :
      (∀ i, X (.inl i) ∈ p.asIdeal ↔ i=q) ∧ (∀ i, X (.inr i) ∈ p.asIdeal ↔ i≠q) := by
    have min : p.asIdeal ∈ Q.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
    have hom := minimalHomogeneous hq min
    have plin := conePrimeLinearHilbertOfBound p.asIdeal hom M N (fun n hn =>
      (dimensionAntitone min.le (n,n)).trans (bound n hn))
    obtain ⟨j,left,right⟩ := branchTimeBasePositiveLeftSupport D oneZero p.asIdeal hom
      ((gen q).2.1 p hp van) plin positive
    have eq : q = j := (left q).mp van
    subst j
    exact ⟨left,right⟩
  have cutSum : (∑ q ∈ W, branchTimeCoordinateLeft D z q) = ∑ p ∈ S, a p := by
    simp only [branchTimeCoordinateLeft,←show T=coneMinimalComponents (branchTimeSectionIdeal D z) from rfl,
      S,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    change (∑ q ∈ W, if X (.inl q)∈p.asIdeal then a p else 0) =
      if 0<e p ∧ ∃ q∈W, X (.inl q)∈p.asIdeal then a p else 0
    by_cases nz : 0 < e p
    · by_cases through : ∃ q∈W, X (.inl q) ∈ p.asIdeal
      · obtain ⟨q,hq,vq⟩ := through
        have left := (support p hp nz q vq).1
        rw [ite_eq_left ⟨nz,⟨q,hq,vq⟩⟩,sum_eq_single q]
        · simp [vq]
        · intro j _ h; simp [left,h]
        · exact fun off => (off hq).elim
      · have off (q : Fin 5) (hq : q∈W) : ¬X (.inl q)∈p.asIdeal := fun van => through ⟨q,hq,van⟩
        rw [ite_eq_right (fun h => through h.2)]
        exact sum_eq_zero fun q hq => ite_eq_right (off q hq)
    · have z₀ : a p = 0 := by simp [a,Nat.eq_zero_of_not_pos nz]
      simp [z₀]
  have count : (∑ p ∈ S, a p) = 2*c := by
    rw [←cutSum]
    simp only [eqc,sum_const,nsmul_eq_mul,show W.card=2 from timeOmittedCoordinatesCount I]
    rfl
  have jh : J.IsHomogeneous (coneDegreeSpace 5) :=
    (coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
      (by rintro _ ⟨rfl⟩; exact ⟨_,grade⟩))
  obtain ⟨_,_,_,len⟩ := coneMinimalPrimeFactors J jh
  have under (p : PrimeSpectrum (BiPoly 5)) (hp : p∈S) : p∈R ∧ a p ≤ b p := by
    obtain ⟨hp,pos,q,hq,vq⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := support p hp pos q vq
    have off (i : Fin 3) : I i ≠ q := fun eq =>
      (mem_sdiff.mp hq).2 (mem_image.mpr ⟨i,mem_univ i,eq⟩)
    have rBase : B ≤ p.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (right _).mpr (off i))
    have rCut : p.asIdeal ∈ J.minimalPrimes := by
      have min : p.asIdeal ∈ Q.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
      exact conePrincipalSectionCommonPrime A min live (rBase supported)
    have lCut : p ∈ coneMinimalComponents (branchLeftCoordinateCut D q) := by
      have min : p.asIdeal ∈ Q.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
      have coord : X (.inl q) ∉ A := by change coneScaleEval D.a D.b (X (.inl q)) ≠ 0; simp [coneScaleEval,D.unitCoords]
      have on := conePrincipalSectionCommonPrime A min coord vq
      simpa [branchLeftCoordinateCut,coneMinimalComponents] using on
    let r := algebraMap (BiPoly 5) (Localization.AtPrime p.asIdeal)
    have ideal : B.map r ≤ (branchTimeBase D).map r :=
      quadricTimeBaseOmittedRightLocal D p.asIdeal I (fun i v => off i ((left _).mp v))
    have lens : coneLocalQuotientLength Q p ≤ coneLocalQuotientLength J p :=
      (gen q).2.2 p lCut g live (ideal (Ideal.mem_map_of_mem r supported))
    have finiteJ : coneLocalQuotientLength J p ≠ ⊤ := by
      rw [len p rCut]
      exact ENat.natCast_ne_top _
    refine ⟨mem_filter.mpr ⟨by simpa [V,coneMinimalComponents] using rCut,rBase⟩,?_⟩
    exact Nat.mul_le_mul_right _ (ENat.toNat_le_toNat lens finiteJ)
  have fixedSum : 2*c ≤ ∑ p ∈ R, b p := by
    rw [←count]
    exact (sum_le_sum (fun p hp => (under p hp).2)).trans
      (sum_le_sum_of_subset_of_nonneg (fun p hp => (under p hp).1) (by simp))
  have lin := branchSurfaceSectionLinearHilbert D full.1 mixed 0 1 g grade live
  have coeff := congrArg Prod.fst (coneLinearHilbertSectionQuotient (le_refl J) jh jh lin)
  rw [coneLinearDegreesOfHilbert lin] at coeff
  change 0*d 0+1*d 1 = ∑ p ∈ V, b p at coeff
  rw [zero_mul,zero_add,one_mul] at coeff
  have split : (∑ p ∈ R, b p) + moving = ∑ p ∈ V, b p :=
    sum_filter_add_sum_filter_not V (fun p => B ≤ p.asIdeal) b
  exact (Nat.add_le_add_right fixedSum moving).trans_eq (split.trans coeff.symm)

open Classical in
theorem quadricRightSectionFixedContribution {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ q : Fin 5, branchTimeCoordinateLeft D z q = c) ∧
      ∀ (I : Fin 3 ↪ Fin 5) (g : BiPoly 5),
        g ∈ coneDegreeSpace 5 (0,1) → coneScaleEval D.a D.b g ≠ 0 →
        let B := Ideal.span (Set.range fun i : Fin 3 => (X (.inr (I i)) : BiPoly 5))
        g ∈ B →
        let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {g}
        let moving := ∑ p ∈ coneMinimalComponents J with ¬B ≤ p.asIdeal,
          (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
        2*c+moving ≤ d 1 :=
  branchRightSectionFixedContribution D full (quadricSectionNoSecondLeftZero D full degree) mixed endPoint


end
end SquareFreeQuintic
