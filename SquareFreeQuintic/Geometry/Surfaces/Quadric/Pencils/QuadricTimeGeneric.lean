/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCycle
public import SquareFreeQuintic.Geometry.Curves.Pencils.CurvePencilAtPrime
import Mathlib.Tactic

/-! A common general time section at the coordinate curves. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type*} [Field K] [Algebra ℂ K]

def branchTimeSectionIdeal (D : Branch K) (z : ℂ) : Ideal (BiPoly 5) :=
  RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {branchTimeSection D.θ z}

def branchLeftCoordinateCut (D : Branch K) (i : Fin 5) : Ideal (BiPoly 5) :=
  RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {X (.inl i)}

private theorem timeMemberOfBase (D : Branch K) (time : Transcendental ℂ D.n) (z : ℂ) :
    branchTimeSection D.θ z ∈ branchTimeBase D := by
  rw [branchTimeBaseEqPencil D time]
  apply Ideal.mem_sup_right
  exact (Ideal.span ({(branchTimePencil D.θ).1,(branchTimePencil D.θ).2} : Set (BiPoly 5))).sub_mem
    (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

open Classical in
/-- The contribution of the actual time section along one coordinate plane. -/
def branchTimeCoordinateLeft (D : Branch K) (z : ℂ) (i : Fin 5) : ℕ :=
  let J := branchTimeSectionIdeal D z
  ∑ p ∈ coneMinimalComponents J with X (.inl i) ∈ p.asIdeal,
    (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1

private theorem leftVariableLive (D : Branch K) (i : Fin 5) :
    X (.inl i) ∉ RingHom.ker (coneScaleEval D.a D.b) := by
  change coneScaleEval D.a D.b (X (.inl i)) ≠ 0
  simp [coneScaleEval,D.unitCoords]

open Classical in
/-- The coordinate contribution can be summed on the fixed list of
minimal components of the coordinate cut, counting zero when the time
section misses one of their generic points. -/
theorem branchTimeCoordinateLeftOnCut (D : Branch K) (time : Transcendental ℂ D.n) (z : ℂ) (i : Fin 5) :
    branchTimeCoordinateLeft D z i =
      ∑ p ∈ coneMinimalComponents (branchLeftCoordinateCut D i),
        (coneLocalQuotientLength (branchTimeSectionIdeal D z) p).toNat*(coneLinearDegrees p.asIdeal).1 := by
  let I := RingHom.ker (coneScaleEval D.a D.b)
  let _ : I.IsPrime := RingHom.ker_isPrime _
  let J := branchTimeSectionIdeal D z
  let H := branchLeftCoordinateCut D i
  let x : BiPoly 5 := X (.inl i)
  let f := branchTimeSection D.θ z
  let S := (coneMinimalComponents J).filter (fun p => x ∈ p.asIdeal)
  let T := coneMinimalComponents H
  have con : S ⊆ T := by
    intro p hp
    obtain ⟨inJ,inX⟩ := mem_filter.mp hp
    have hJ : p.asIdeal ∈ J.minimalPrimes := by simpa [coneMinimalComponents] using inJ
    have hH := conePrincipalSectionCommonPrime I hJ (leftVariableLive D i) inX
    simpa [T,H,I,branchLeftCoordinateCut,coneMinimalComponents] using hH
  change ∑ p ∈ S, _ = ∑ p ∈ T, _
  apply sum_subset con
  intro p hp abs
  have hH : p.asIdeal ∈ H.minimalPrimes := by simpa [T,coneMinimalComponents] using hp
  have nf : f ∉ p.asIdeal := by
    intro pf
    have hJ := conePrincipalSectionCommonPrime I hH (branchTimeSectionLive D time z) pf
    exact abs (mem_filter.mpr ⟨by simpa [J,branchTimeSectionIdeal,coneMinimalComponents] using hJ,
      hH.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))⟩)
  have nle : ¬ J ≤ p.asIdeal := fun h => nf (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
  change (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1 = 0
  simp [coneLocalQuotientLengthOfNotLe J p nle]

private theorem timeCoordinatePrimeGeneric (D : Branch K) (time : Transcendental ℂ D.n)
    (p : PrimeSpectrum (BiPoly 5)) (i : Fin 5) (min : p.asIdeal ∈ (branchLeftCoordinateCut D i).minimalPrimes) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad,
      (¬branchTimeBase D ≤ p.asIdeal → branchTimeSection D.θ z ∉ p.asIdeal) ∧
      let f := algebraMap (BiPoly 5) (Localization.AtPrime p.asIdeal)
      ∀ g : BiPoly 5, coneScaleEval D.a D.b g ≠ 0 → f g ∈ (branchTimeBase D).map f →
        coneLocalQuotientLength (branchTimeSectionIdeal D z) p ≤
          coneLocalQuotientLength (RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {g}) p := by
  let I := RingHom.ker (coneScaleEval D.a D.b)
  have incl : I ≤ p.asIdeal := le_sup_left.trans min.le
  by_cases off : branchTimeBase D ≤ p.asIdeal
  · let N := (branchTimePencil D.θ).1
    let L := (branchTimePencil D.θ).2
    let A := BiPoly 5 ⧸ I
    let q := Ideal.Quotient.mk I
    let _ : I.IsPrime := RingHom.ker_isPrime _
    let _ : (p.asIdeal.map q).IsPrime := Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le incl)
    let v : PrimeSpectrum A := ⟨p.asIdeal.map q,inferInstance⟩
    let _ : v.asIdeal.IsPrime := v.isPrime
    have same : PrimeSpectrum.comap q v = p := by
      apply PrimeSpectrum.ext
      exact (Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective _).trans
        (by rw [←RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr incl])
    have cut : v.asIdeal ∈ (Ideal.span {q (X (.inl i))}).minimalPrimes :=
      (principalSectionMinimalPrimeQuotient I p.asIdeal (X (.inl i)) incl).mp min
    have nMem : N ∈ p.asIdeal := off (by
      rw [branchTimeBaseEqPencil D time]
      exact Ideal.mem_sup_right (Ideal.subset_span (by simp [N])))
    have nLive : q N ≠ 0 := by
      intro eq
      have live := branchTimeSectionLive D time 0
      apply live
      have vanish : N ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp eq
      change coneScaleEval D.a D.b N = 0 at vanish
      simpa [branchTimeSection,N] using vanish
    obtain ⟨bad,fin,order⟩ := finiteTypeCurvePencilColengthOffFinite (k := ℂ) v cut (q N) (q L)
      nLive (Ideal.mem_map_of_mem q nMem)
    refine ⟨bad,fin,fun z hz => ⟨fun e => (e off).elim,?_⟩⟩
    dsimp only
    intro g nz within
    let R := Localization.AtPrime v.asIdeal
    let r := algebraMap A R
    have norm (s : ℂ) : q (branchTimeSection D.θ s) = q N-algebraMap ℂ A s*q L := by
      simp only [branchTimeSection,N,L,map_sub,map_mul]
      rfl
    have mem : r (q g) ∈ Ideal.span ({r (q N),r (q L)} : Set R) := by
      have fromLocal := coneLocalIdealMemberQuotient I (branchTimeBase D) v g
      dsimp only at fromLocal
      rw [same] at fromLocal
      have h := fromLocal within
      have eq : (branchTimeBase D).map q = Ideal.span {q N,q L} := by
        rw [branchTimeBaseEqPencil D time,Ideal.map_sup,Ideal.map_span,Set.image_pair]
        change I.map q ⊔ Ideal.span {q N,q L} = _
        rw [show I.map q = ⊥ by rw [Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker],bot_sup_eq]
      rwa [eq,Ideal.map_span,Set.image_pair] at h
    have live : q g ≠ 0 := fun h => nz (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have len (u : BiPoly 5) : coneLocalQuotientLength (I ⊔ Ideal.span {u}) p =
        coneLocalQuotientLength (Ideal.span {q u}) v := by
      have h := coneLocalQuotientLengthLift I (I ⊔ Ideal.span {u}) v le_sup_left
      dsimp only at h
      rw [same,principalSectionMapQuotient I u] at h
      exact h
    change coneLocalQuotientLength (I ⊔ Ideal.span {branchTimeSection D.θ z}) p ≤
      coneLocalQuotientLength (I ⊔ Ideal.span {g}) p
    rw [len,len,norm z]
    exact order z hz _ mem live
  · let bad := {z : ℂ | branchTimeSection D.θ z ∈ p.asIdeal}
    refine ⟨bad,branchTimeSectionOffBase D time p.asIdeal incl off,fun z hz => ⟨fun _ => hz,?_⟩⟩
    dsimp only
    intro g _ _
    have nle : ¬ branchTimeSectionIdeal D z ≤ p.asIdeal := fun h =>
      hz (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    simp [coneLocalQuotientLengthOfNotLe _ p nle]

open Classical in
/-- One finite exceptional set works for all five coordinate cuts. Off
it, the fixed component sum along every coordinate attains its minimum.
No non-fixed generic component of a coordinate cut occurs in this member. -/
theorem branchTimeCoordinateGeneric (D : Branch K) (time : Transcendental ℂ D.n) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad, ∀ i : Fin 5,
      (∀ t : ℂ, branchTimeCoordinateLeft D z i ≤ branchTimeCoordinateLeft D t i) ∧
      (∀ p ∈ coneMinimalComponents (branchTimeSectionIdeal D z),
        X (.inl i) ∈ p.asIdeal → branchTimeBase D ≤ p.asIdeal) ∧
      ∀ p ∈ coneMinimalComponents (branchLeftCoordinateCut D i),
        let f := algebraMap (BiPoly 5) (Localization.AtPrime p.asIdeal)
        ∀ g : BiPoly 5, coneScaleEval D.a D.b g ≠ 0 → f g ∈ (branchTimeBase D).map f →
          coneLocalQuotientLength (branchTimeSectionIdeal D z) p ≤
            coneLocalQuotientLength (RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {g}) p := by
  let T i := coneMinimalComponents (branchLeftCoordinateCut D i)
  let _ : (RingHom.ker (coneScaleEval D.a D.b)).IsPrime := RingHom.ker_isPrime _
  have atPrime (i : Fin 5) (p : PrimeSpectrum (BiPoly 5)) (hp : p ∈ T i) :=
    timeCoordinatePrimeGeneric D time p i (by simpa [T,coneMinimalComponents] using hp)
  choose bad finite good using atPrime
  let forbidden := ⋃ i : Fin 5, ⋃ p : {p // p ∈ T i}, bad i p.1 p.2
  have fin : forbidden.Finite := Set.finite_iUnion (fun i => Set.finite_iUnion (fun p => finite i p.1 p.2))
  refine ⟨forbidden,fin,fun z hz i => ?_⟩
  have atGood (p) (hp : p ∈ T i) := good i p hp z
    (fun b => hz (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨p,hp⟩,b⟩⟩))
  refine ⟨?_,?_,fun p hp => (atGood p hp).2⟩
  · intro t
    rw [branchTimeCoordinateLeftOnCut D time,branchTimeCoordinateLeftOnCut D time]
    apply sum_le_sum
    intro p hp
    have min : p.asIdeal ∈ (branchLeftCoordinateCut D i).minimalPrimes := by simpa [T,coneMinimalComponents] using hp
    have bound : coneLocalQuotientLength (branchTimeSectionIdeal D z) p ≤
        coneLocalQuotientLength (branchTimeSectionIdeal D t) p :=
      (atGood p hp).2 (branchTimeSection D.θ t) (branchTimeSectionLive D time t)
        (Ideal.mem_map_of_mem _ (timeMemberOfBase D time t))
    have finiteT : coneLocalQuotientLength (branchTimeSectionIdeal D t) p ≠ ⊤ := by
      by_cases through : branchTimeSection D.θ t ∈ p.asIdeal
      · have m := conePrincipalSectionCommonPrime (RingHom.ker (coneScaleEval D.a D.b)) min
          (branchTimeSectionLive D time t) through
        obtain ⟨_,_,_,len⟩ := coneMinimalPrimeFactors (branchTimeSectionIdeal D t)
          ((coneScaleKernelHomogeneous D.a D.b).sup (Ideal.homogeneous_span _ _
            (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ t⟩)))
        rw [len p m]
        exact ENat.natCast_ne_top _
      · have nle : ¬ branchTimeSectionIdeal D t ≤ p.asIdeal := fun h =>
          through (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        simp [coneLocalQuotientLengthOfNotLe _ p nle]
    exact Nat.mul_le_mul_right _ (ENat.toNat_le_toNat bound finiteT)
  · intro p hp px
    have min : p.asIdeal ∈ (branchTimeSectionIdeal D z).minimalPrimes := by
      simpa [coneMinimalComponents] using hp
    have on : p ∈ T i := by
      simpa [T,branchLeftCoordinateCut,coneMinimalComponents] using
        conePrincipalSectionCommonPrime (RingHom.ker (coneScaleEval D.a D.b)) min (leftVariableLive D i) px
    exact not_not.mp (fun off => (atGood p on).1 off (min.le (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _))))

end
end SquareFreeQuintic
