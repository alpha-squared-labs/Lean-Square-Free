/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import Mathlib.Tactic

/-! Associativity of Hilbert degree with the generic scheme lengths of the top components. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset
noncomputable section
variable {k : Type*} [Field k] {r : ℕ}
private abbrev A (r : ℕ) (k : Type*) [Field k] := MvPolynomial (Fin r) k

private theorem topMinimal {I : Ideal (A r k)} {p : PrimeSpectrum (A r k)} {h : ℕ}
    (dim : affineDimension I=h+1) (le : I≤p.asIdeal) (dp : affineDimension p.asIdeal=h+1) :
    p.asIdeal∈I.minimalPrimes := by
  refine ⟨⟨p.isPrime,le⟩,?_⟩
  intro J hJ small
  let _ : J.IsPrime := hJ.1
  have bd := fibreCentreQuotientDimension hJ.2
  have lo := fibreCentreQuotientDimension small
  have eqn := prime_same_dimension_eq J p.asIdeal small (by omega : affineDimension J=h+1) dp
  exact eqn.ge

open Classical in
private theorem countLength {R : Type*} [CommRing R] {I : Ideal R} (L : List (PrimeSpectrum R))
    (contains : ∀ p∈L,I≤p.asIdeal) (q : PrimeSpectrum R) (minq : q.asIdeal∈I.minimalPrimes) :
    (L.map (fun p => coneLocalQuotientLength p.asIdeal q)).sum = (L.count q : ℕ∞) := by
  classical
  let S := Localization.AtPrime q.asIdeal
  have term (p : PrimeSpectrum R) (hp : p∈L) :
      coneLocalQuotientLength p.asIdeal q = if p=q then 1 else 0 := by
    split_ifs with eqn
    · subst p
      change Module.length S (S ⧸ q.asIdeal.map (algebraMap R S))=1
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal S]
      exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal S).out)
    · have outside : ¬p.asIdeal≤q.asIdeal := fun le =>
        eqn (PrimeSpectrum.ext (le.antisymm (minq.2 ⟨p.isPrime,contains p hp⟩ le)))
      change Module.length S (S ⧸ p.asIdeal.map (algebraMap R S))=0
      rw [IsLocalization.AtPrime.map_eq_top_of_not_le S outside]
      exact Module.length_eq_zero
  rw [List.map_congr_left term]
  clear term contains
  induction L with
  | nil => simp
  | cons p L ih =>
    by_cases eqn : p=q <;> simp [eqn,ih,add_comm]

private theorem localPositive {R : Type*} [CommRing R] {I : Ideal R} (q : PrimeSpectrum R)
    (le : I≤q.asIdeal) : 0<coneLocalQuotientLength I q := by
  let S := Localization.AtPrime q.asIdeal
  have sub := Ideal.map_mono (f := algebraMap R S) le
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal S] at sub
  have proper := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top sub
  let _ := Ideal.Quotient.nontrivial_iff.mpr proper
  exact Module.length_pos

open Classical in
/-- The top-dimensional primes of a positive-dimensional homogeneous cone
are precisely the components in the degree sum. Each carries its finite,
positive local quotient length, including when the cone is nonreduced. -/
theorem fibreCentreDegreeAssociativity (I : Ideal (MvPolynomial (Fin r) k))
    (hom : ∀ f∈I, ∀ n, homogeneousComponent n f∈I) {h : ℕ} (dim : affineDimension I=h+1) :
    ∃ T : Finset (PrimeSpectrum (MvPolynomial (Fin r) k)),
      (∀ p,p∈T ↔ I≤p.asIdeal ∧ affineDimension p.asIdeal=h+1) ∧
      (∀ p∈T, p.asIdeal∈I.minimalPrimes ∧
        (∀ f∈p.asIdeal, ∀ n, homogeneousComponent n f∈p.asIdeal) ∧
        coneLocalQuotientLength I p≠⊤ ∧ 0<(coneLocalQuotientLength I p).toNat) ∧
      affineDegree I=∑ p∈T,((coneLocalQuotientLength I p).toNat:ℚ)*affineDegree p.asIdeal := by
  classical
  obtain ⟨L,pr,coeff,lens⟩ := fibreCentreHomogeneousPrimeFactors I hom
  let T := L.toFinset.filter (fun p => affineDimension p.asIdeal=h+1)
  have count (q : PrimeSpectrum (A r k)) (minq : q.asIdeal∈I.minimalPrimes) :
      coneLocalQuotientLength I q=(L.count q:ℕ∞) := (lens q).trans (countLength L (fun p hp => (pr p hp).1) q minq)
  have listMem (q : PrimeSpectrum (A r k)) (minq : q.asIdeal∈I.minimalPrimes) : q∈L := by
    by_contra out
    have pos := localPositive q minq.le
    rw [count q minq,List.count_eq_zero_of_not_mem out,Nat.cast_zero] at pos
    exact (lt_irrefl _ pos)
  have mem (p : PrimeSpectrum (A r k)) : p∈T ↔ I≤p.asIdeal ∧ affineDimension p.asIdeal=h+1 := by
    simp only [T,mem_filter,List.mem_toFinset]
    exact ⟨fun hp => ⟨(pr p hp.1).1,hp.2⟩,fun hp => ⟨listMem p (topMinimal dim hp.1 hp.2),hp.2⟩⟩
  refine ⟨T,mem,?_,?_⟩
  · intro p hp
    obtain ⟨le,eqn⟩ := (mem p).mp hp
    have minp := topMinimal dim le eqn
    refine ⟨minp,(pr p (listMem p minp)).2,?_,?_⟩
    · simp [count p minp]
    · simpa only [count p minp,ENat.toNat_natCast] using List.count_pos_iff.mpr (listMem p minp)
  · let c (p : PrimeSpectrum (A r k)) := (coordinateHilbert p.asIdeal).coeff (h+1)
    have leading := coeff (h+1) dim.le
    rw [Finset.sum_list_map_count] at leading
    have restrict : ∑ p∈L.toFinset,L.count p • c p=∑ p∈T,L.count p • c p := by
      apply (sum_subset (filter_subset ..) ?_).symm
      intro p hp out
      have bd := (fibreCentreQuotientDimension (pr p (List.mem_toFinset.mp hp)).1).trans dim.le
      have lt : affineDimension p.asIdeal<h+1 := lt_of_le_of_ne bd (fun eqn => out (mem_filter.mpr ⟨hp,eqn⟩))
      simp [c,Polynomial.coeff_eq_zero_of_natDegree_lt lt]
    change (coordinateHilbert I).coeff (h+1) = ∑ p∈L.toFinset,L.count p • c p at leading
    rw [affineDegree,dim,leading,restrict,Finset.mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨le,dp⟩ := (mem p).mp hp
    rw [count p (topMinimal dim le dp),ENat.toNat_natCast,affineDegree,dp,nsmul_eq_mul]
    dsimp only [c]
    ring

end
end SquareFreeQuintic
