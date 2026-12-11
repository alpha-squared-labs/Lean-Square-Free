/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeSubquotientFiltration
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeSubquotientFiltration
import Mathlib.Tactic

/-! The Hilbert coefficient and localized lengths of an ordinary homogeneous subquotient. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type*} [Field k] {r : ℕ}
local notation "A" => MvPolynomial (Fin r) k

private theorem homogeneousSubquotientFactors (I J N : Ideal A) (le : I ≤ J)
    (hi : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I)
    (hj : ∀ p ∈ J, ∀ j, homogeneousComponent j p ∈ J) (ann : N * J ≤ I) {h : ℕ}
    (bound : affineDimension N ≤ h) :
    ∃ L : List (PrimeSpectrum A), (∀ p ∈ L, N ≤ p.asIdeal) ∧
      (coordinateHilbert I - coordinateHilbert J).natDegree ≤ h ∧
      (coordinateHilbert I - coordinateHilbert J).coeff h =
        (L.map (fun p => (coordinateHilbert p.asIdeal).coeff h)).sum ∧
      ∀ p, coneLocalSubquotientLength I J p = (L.map (fun q => coneLocalQuotientLength q.asIdeal p)).sum := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases same : I = J
    · subst I
      refine ⟨[],by simp,by simp,by simp,fun p => ?_⟩
      let S := Localization.AtPrime p.asIdeal
      let W := J.map (algebraMap A S)
      change Module.length S (Submodule.map W.mkQ W) = 0
      rw [Submodule.mkQ_map_self]
      exact Module.length_eq_zero
    obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le same)
    obtain ⟨d,nd⟩ : ∃ d, homogeneousComponent d u ∉ I := by
      by_contra! all
      exact nu ((mem_iff_homogeneousComponent_mem ((graded I).mp hi) u).mpr all)
    let x := homogeneousComponent d u
    have hx : x ∈ J := hj u hu d
    have deg : x.IsHomogeneous d := homogeneousComponent_isHomogeneous ..
    let K := I ⊔ Ideal.span {x}
    let C := I.colon {x}
    have lt : I < K := lt_of_le_of_ne le_sup_left
      (fun e => nd (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))
    have kJ : K ≤ J := sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    have hk := (graded K).mpr (((graded I).mp hi).sup
      (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨d,deg⟩)))
    have hc (p : A) (hp : p ∈ C) (j : ℕ) : homogeneousComponent j p ∈ C := by
      have mem := hi (p*x) (Submodule.mem_colon_singleton.mp hp) (j+d)
      rw [deg.homogeneousComponent_mul_right,ite_eq_left (Nat.le_add_left d j),Nat.add_sub_cancel] at mem
      exact Submodule.mem_colon_singleton.mpr mem
    have nC : N ≤ C := fun a ha => Submodule.mem_colon_singleton.mpr (ann (Ideal.mul_mem_mul ha hx))
    have cBound := (fibreCentreQuotientDimension nC).trans bound
    obtain ⟨U,contains,dk,ck,lk⟩ := ih K lt kJ hk (ann.trans lt.le)
    obtain ⟨V,pv,cv,lv⟩ := fibreCentreHomogeneousPrimeFactors C hc
    have identity : coordinateHilbert I - coordinateHilbert J =
        coordinateHilbert K - coordinateHilbert J + Polynomial.taylor (-(d:ℚ)) (coordinateHilbert C) := by
      have eqn := congrArg (Polynomial.taylor (-(d:ℚ))) (fibreCentreHilbertColonPolynomial I hi deg)
      simp only [map_add,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero] at eqn
      change coordinateHilbert I = coordinateHilbert K + _ at eqn
      rw [eqn]
      abel
    refine ⟨U++V,?_,?_,?_,?_⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (contains p) (fun hv => nC.trans (pv p hv).1)
    · rw [identity]
      exact (Polynomial.natDegree_add_le ..).trans (max_le dk (by rw [Polynomial.natDegree_taylor]; exact cBound))
    · rw [identity,Polynomial.coeff_add,coeff_taylor_high _ _ h cBound,ck,cv h cBound,List.map_append,List.sum_append]
    · intro p
      rw [localSubquotientStep I J x hx p,lv p,lk p,List.map_append,List.sum_append,add_comm]

/-- For a subquotient killed by a homogeneous section ideal, the coefficient in
the section's top dimension is the sum of its localized lengths times the degrees
of the corresponding components. -/
theorem fibreCentreSubquotientDegree (I J N : Ideal A) (le : I ≤ J)
    (hi : ∀ p ∈ I, ∀ j, homogeneousComponent j p ∈ I)
    (hj : ∀ p ∈ J, ∀ j, homogeneousComponent j p ∈ J) (ann : N * J ≤ I) {h : ℕ}
    (dim : affineDimension N = h+1) (T : Finset (PrimeSpectrum A))
    (top : ∀ p, p ∈ T ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = h+1) :
    (coordinateHilbert I - coordinateHilbert J).natDegree ≤ h+1 ∧
    (∀ p ∈ T, coneLocalSubquotientLength I J p ≠ ⊤) ∧
    (((h+1).factorial : ℚ) * (coordinateHilbert I - coordinateHilbert J).coeff (h+1) =
      ∑ p ∈ T, ((coneLocalSubquotientLength I J p).toNat : ℚ) * affineDegree p.asIdeal) := by
  classical
  obtain ⟨L,contains,bound,coeff,lens⟩ := homogeneousSubquotientFactors I J N le hi hj ann dim.le
  have count (p : PrimeSpectrum A) (hp : p ∈ T) : coneLocalSubquotientLength I J p = (L.count p : ℕ∞) := by
    obtain ⟨incl,dp⟩ := (top p).mp hp
    exact (lens p).trans (countLength L contains p (topMinimal dim incl dp))
  refine ⟨bound,fun p hp => count p hp ▸ ENat.natCast_ne_top _,?_⟩
  let c (p : PrimeSpectrum A) := (coordinateHilbert p.asIdeal).coeff (h+1)
  rw [Finset.sum_list_map_count] at coeff
  have joined : ∑ p ∈ L.toFinset ∪ T, L.count p • c p = ∑ p ∈ L.toFinset, L.count p • c p := by
    apply (sum_subset subset_union_left ?_).symm
    intro p _ out
    rw [List.count_eq_zero_of_not_mem (fun hp => out (List.mem_toFinset.mpr hp)),zero_smul]
  have restrict : ∑ p ∈ L.toFinset ∪ T, L.count p • c p = ∑ p ∈ T, L.count p • c p := by
    apply (sum_subset subset_union_right ?_).symm
    intro p hp out
    have hl := (List.mem_toFinset.mp ((mem_union.mp hp).resolve_right out))
    have bd := (fibreCentreQuotientDimension (contains p hl)).trans dim.le
    have lt : affineDimension p.asIdeal < h+1 := lt_of_le_of_ne bd (fun e => out ((top p).mpr ⟨contains p hl,e⟩))
    simp [c,Polynomial.coeff_eq_zero_of_natDegree_lt lt]
  change (coordinateHilbert I - coordinateHilbert J).coeff (h+1) = ∑ p ∈ L.toFinset, L.count p • c p at coeff
  rw [coeff,←joined,restrict,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [count p hp,ENat.toNat_natCast,affineDegree,(top p).mp hp |>.2,nsmul_eq_mul]
  dsimp only [c]
  ring

end
end SquareFreeQuintic
