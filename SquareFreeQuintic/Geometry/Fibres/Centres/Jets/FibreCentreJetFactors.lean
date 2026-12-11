/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import TauCeti.LinearAlgebra.Exact

/-! Prime factors controlling finite jets of the full homogeneous limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Module
noncomputable section

private theorem mappedRankCut {k S R : Type*} [Field k] [CommRing S] [CommRing R] [Algebra k R]
    (φ : S →+* R) (I : Ideal S) (K : Ideal R) (finite : Module.Finite k (R ⧸ K)) (f : S) :
    finrank k (R ⧸ (I.map φ ⊔ K)) ≤
      finrank k (R ⧸ ((I ⊔ Ideal.span {f}).map φ ⊔ K)) +
      finrank k (R ⧸ ((I.colon {f}).map φ ⊔ K)) := by
  let A := I.map φ ⊔ K
  let b := φ f
  let B := (I.colon {f}).map φ ⊔ K
  let _ : Module.Finite k (R ⧸ K) := finite
  let _ : Module.Finite k (R ⧸ A) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ k (show K ≤ A from le_sup_right)).toLinearMap (Ideal.Quotient.factor_surjective le_sup_right)
  let _ : Module.Finite k (R ⧸ B) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ k (show K ≤ B from le_sup_right)).toLinearMap (Ideal.Quotient.factor_surjective le_sup_right)
  let mul := TauCeti.ColonQuotient.mulColon k A b
  let proj := (Ideal.Quotient.factorₐ k (show A ≤ A ⊔ Ideal.span {b} from le_sup_left)).toLinearMap
  have inj : Function.Injective mul := TauCeti.ColonQuotient.mulColon_injective k A b
  have onto : Function.Surjective proj := Ideal.Quotient.factor_surjective le_sup_left
  let _ : Module.Finite k (R ⧸ A.colon {b}) := Module.Finite.of_injective mul inj
  have ranks := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact mul proj
    (TauCeti.ColonQuotient.exact_mulColon_factorₐ k A b)
  rw [LinearMap.finrank_range_of_inj inj, LinearMap.range_eq_top.mpr onto, finrank_top] at ranks
  have col : B ≤ A.colon {b} := by
    apply sup_le _ (le_sup_right.trans Ideal.le_colon)
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change φ x ∈ A.colon {b}
    apply Submodule.mem_colon_singleton.mpr
    change φ x * φ f ∈ A
    rw [← map_mul]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem φ (Submodule.mem_colon_singleton.mp hx))
  have left : finrank k (R ⧸ A.colon {b}) ≤ finrank k (R ⧸ B) :=
    LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ k col).toLinearMap)
      (Ideal.Quotient.factor_surjective col)
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_right_comm]
  exact ranks.le.trans ((Nat.add_le_add_right left _).trans_eq (Nat.add_comm ..))

/-- One list of homogeneous prime factors computes all generic lengths
and bounds the dimension after every finite truncation of any affine image.
The bound applies to the full scheme, including embedded components. -/
theorem fibreCentreHomogeneousJetFactors {k : Type*} [Field k] {r : ℕ}
    (I : Ideal (MvPolynomial (Fin r) k)) (hom : ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I) :
    ∃ L : List (PrimeSpectrum (MvPolynomial (Fin r) k)),
      (∀ p ∈ L, I ≤ p.asIdeal ∧ ∀ f ∈ p.asIdeal, ∀ n, homogeneousComponent n f ∈ p.asIdeal) ∧
      (∀ q, coneLocalQuotientLength I q = (L.map (fun p => coneLocalQuotientLength p.asIdeal q)).sum) ∧
      ∀ {R : Type*} [CommRing R] [Algebra k R] (φ : MvPolynomial (Fin r) k →+* R) (K : Ideal R),
        Module.Finite k (R ⧸ K) →
        finrank k (R ⧸ (I.map φ ⊔ K)) ≤ (L.map (fun p => finrank k (R ⧸ (p.asIdeal.map φ ⊔ K)))).sum := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases top : I = ⊤
    · subst I
      refine ⟨[], by simp, ?_, ?_⟩
      · simp [coneLocalQuotientLength, Ideal.map_top, Module.length_eq_zero]
      · simp [Ideal.map_top, finrank_zero_of_subsingleton]
    by_cases prime : Ideal.IsPrime I
    · exact ⟨[⟨I,prime⟩], by simpa only [List.mem_singleton,forall_eq] using (And.intro (le_refl I) hom),
        by simp, by simp⟩
    obtain ⟨_, f, _, ltJ, ltC, hj, hc⟩ := nonprimeSplit I hom top prime
    let J := I ⊔ Ideal.span {f}
    let C := I.colon {f}
    obtain ⟨L, hL, lenL, rankL⟩ := ih J ltJ hj
    obtain ⟨M, hM, lenM, rankM⟩ := ih C ltC hc
    refine ⟨L ++ M, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨ltJ.le.trans (hL p hp).1,(hL p hp).2⟩
      · exact ⟨ltC.le.trans (hM p hp).1,(hM p hp).2⟩
    · intro q
      rw [localLengthCut I f q, List.map_append, List.sum_append, ← lenL q, ← lenM q]
    · intro R _ _ φ K finite
      rw [List.map_append, List.sum_append]
      exact (mappedRankCut φ I K finite f).trans (Nat.add_le_add (rankL φ K finite) (rankM φ K finite))

end
end SquareFreeQuintic
