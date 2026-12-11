/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceHilbertCoordinates
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.GenericCuts
import Mathlib.Analysis.Polynomial.Basic

/-! Along the diagonal, the normalized biprojective Hilbert function is
the ordinary filtered Hilbert function of the Segre products. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Filter
open scoped Topology
noncomputable section

private def productsOfLength {n : ℕ} {K : Type*} [CommMonoid K] (z : Fin n → K) (k : ℕ) : Set K :=
  Set.range fun f : Fin k → Fin n => ∏ i, z (f i)

private theorem product_count {n : ℕ} {K : Type*} [CommMonoid K] (z : Fin n → K) (k : ℕ) (w : K) :
    w ∈ productsOfLength z k ↔ ∃ m : Fin n → ℕ, (∑ i, m i) = k ∧ ∏ i, z i^m i = w := by
  classical
  constructor
  · rintro ⟨f,rfl⟩
    let m (i : Fin n) := (univ.filter (fun j => f j = i)).card
    refine ⟨m,?_,?_⟩
    · simpa [m] using (sum_fiberwise' (univ : Finset (Fin k)) f (fun _ => (1:ℕ)))
    · simpa [m] using (prod_fiberwise' (univ : Finset (Fin k)) f z)
  · rintro ⟨m,hm,rfl⟩
    let e : (Σ i : Fin n, Fin (m i)) ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hm)
    refine ⟨fun j => (e.symm j).1,?_⟩
    exact (Fintype.prod_equiv e.symm _ (fun j => z j.1) (by simp)).trans (by simp [Fintype.prod_sigma])

/-- Multiplication of the two coordinate spans gives the entire piece in each bidegree. -/
theorem biMonomialSpanPowers {h : ℕ} {K : Type*} [CommSemiring K] [Algebra ℂ K]
    (a b : Fin h → K) (l s : ℕ) :
    Submodule.span ℂ (biMonomialValues a b l s) =
      (Submodule.span ℂ (Set.range a))^l * (Submodule.span ℂ (Set.range b))^s := by
  classical
  open scoped Pointwise in
  have words (z : Fin h → K) (j : ℕ) : (Set.range z)^j = productsOfLength z j := by
    ext w
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨f,hf,rfl⟩
      choose v hv using hf
      exact ⟨v,Finset.prod_congr rfl (fun i _ => hv i)⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,fun i => ⟨v i,rfl⟩,rfl⟩
  rw [Submodule.span_pow,Submodule.span_pow,Submodule.span_mul_span,words,words]
  congr 1
  ext w
  constructor
  · rintro ⟨I,J,hI,hJ,rfl⟩
    exact ⟨_,(product_count a l _).mpr ⟨I,hI,rfl⟩,_,(product_count b s _).mpr ⟨J,hJ,rfl⟩,
      prod_mul_distrib.symm⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨I,hI,rfl⟩ := (product_count a l u).mp hu
    obtain ⟨J,hJ,rfl⟩ := (product_count b s v).mp hv
    exact ⟨I,J,hI,hJ,prod_mul_distrib.symm⟩

private theorem segre_words {h n : ℕ} {K : Type*} [CommSemiring K] (x y : Fin h → K)
    (e : Fin n ≃ Fin h × Fin h) (k : ℕ) :
    biMonomialValues x y k k = productsOfLength (fun j => x (e j).1*y (e j).2) k := by
  ext w
  constructor
  · rintro ⟨I,J,hi,hj,rfl⟩
    obtain ⟨f,hf⟩ := (product_count x k _).mpr ⟨I,hi,rfl⟩
    obtain ⟨g,hg⟩ := (product_count y k _).mpr ⟨J,hj,rfl⟩
    exact ⟨fun j => e.symm (f j,g j),by simp only [Equiv.apply_symm_apply,prod_mul_distrib,hf,hg]⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨I,hi,hI⟩ := (product_count x k _).mp ⟨fun j => (e (f j)).1,rfl⟩
    obtain ⟨J,hj,hJ⟩ := (product_count y k _).mp ⟨fun j => (e (f j)).2,rfl⟩
    exact ⟨I,J,hi,hj,by simp only [prod_mul_distrib,hI,hJ]⟩

private theorem total_space_words {n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (z : Fin n → K) (o : Fin n) (one : z o = 1) (k : ℕ) :
    (OAI.QuarticPowerFree.totalSpace k).map (aeval (R := ℂ) z).toLinearMap =
      Submodule.span ℂ (productsOfLength z k) := by
  classical
  rw [OAI.QuarticPowerFree.totalSpace,restrictSupport_eq_span,Submodule.map_span,Set.image_image]
  congr 1
  ext w
  have degree (m : Fin n →₀ ℕ) : m.degree = ∑ i, m i := by
    change m.sum (fun _ e => e) = _
    rw [Finsupp.sum_fintype]; simp
  have val (m : Fin n →₀ ℕ) : aeval z (monomial m (1:ℂ)) = ∏ i, z i ^ m i := by
    simp [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  constructor
  · rintro ⟨m,hm,rfl⟩
    change m.degree ≤ k at hm
    let bump (i : Fin n) := m i + if i = o then k-m.degree else 0
    apply (product_count z k _).mpr
    refine ⟨bump,by simp [bump,sum_add_distrib,← degree,hm],?_⟩
    change _ = aeval z (monomial m 1)
    rw [val]
    apply prod_congr rfl
    intro i _
    by_cases hi : i = o <;> simp [bump,hi,one]
  · intro hw
    obtain ⟨m,hm,hv⟩ := (product_count z k _).mp hw
    let d := Finsupp.equivFunOnFinite.symm m
    exact ⟨d,(degree d).trans_le hm.le,(val d).trans hv⟩

private theorem affine_words_polynomial {n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (z : Fin n → K) (o : Fin n) (one : z o = 1)
    (top : IntermediateField.adjoin ℂ (Set.range z) = ⊤) {r : ℕ} (rank : Algebra.trdeg ℂ K = r) :
    ∃ P : Polynomial ℚ, P.natDegree = r ∧ 0 < P.leadingCoeff ∧
      ∀ᶠ k : ℕ in atTop, (Module.finrank ℂ (Submodule.span ℂ (productsOfLength z k)) : ℚ) = P.eval (k : ℚ) := by
  classical
  let f := aeval (R := ℂ) z
  let I := RingHom.ker f.toRingHom
  have prime : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,_,_,_,lead,k₀,bound⟩ := OAI.QuarticPowerFree.coordinate_hilbert_degree_independent I prime.ne_top
  have eventually := eventually_atTop.mpr ⟨k₀,bound⟩
  have deg := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I P eventually
  have alg : Algebra.IsAlgebraic f.range K := by
    rw [← Algebra.adjoin_range_eq_range_aeval ℂ z]
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [top]
    exact ⟨fun v => isAlgebraic_algebraMap (R := (⊤ : IntermediateField ℂ K)) ⟨v,trivial⟩⟩
  have : FaithfulSMul ℂ f.range :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ f.range).injective
  have : FaithfulSMul f.range K :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr Subtype.val_injective
  have tower := trdeg_add_eq ℂ f.range (A := K)
  rw [trdeg_eq_zero_iff.mpr alg,add_zero,rank] at tower
  have eqv := (Ideal.quotientKerEquivRange f).lift_trdeg_eq
  change Cardinal.lift (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I)) = Cardinal.lift (Algebra.trdeg ℂ f.range) at eqv
  rw [← deg,tower] at eqv
  have dr : P.natDegree = r := by simpa using eqv
  refine ⟨P,dr,lt_of_lt_of_le (by positivity) lead,?_⟩
  filter_upwards [eventually] with k hk
  rw [← total_space_words z o one]
  let q := Ideal.Quotient.mkₐ ℂ I
  let g : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] K := Ideal.kerLiftAlg f
  have eqn : g.toLinearMap.comp q.toLinearMap = f.toLinearMap := rfl
  rw [← eqn,Submodule.map_comp q.toLinearMap g.toLinearMap]
  rw [← (Submodule.equivMapOfInjective g.toLinearMap (Ideal.kerLiftAlg_injective f) _).finrank_eq]
  exact hk

/-- The field generated by the normalized blocks has transcendence degree
equal to the degree of the ordinary diagonal Hilbert polynomial. -/
theorem diagonalHilbertPolynomial {h : ℕ} {K : Type*} [Field K] [Algebra ℂ K] (x y : Fin h → K)
    (o : Fin h) (one : x o = 1 ∧ y o = 1) {r : ℕ} (rank : Algebra.trdeg ℂ K = r)
    (top : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range y) = ⊤) :
    ∃ P : Polynomial ℚ, P.natDegree = r ∧ 0 < P.leadingCoeff ∧
      ∀ᶠ k : ℕ in atTop, (biHilbert x y k k : ℚ) = P.eval (k : ℚ) := by
  let e := (Fintype.equivFin (Fin h × Fin h)).symm
  let z (j) := x (e j).1*y (e j).2
  have zmem (i j : Fin h) : x i*y j ∈ IntermediateField.adjoin ℂ (Set.range z) :=
    IntermediateField.subset_adjoin ℂ _ ⟨e.symm (i,j),by simp [z]⟩
  have contains : IntermediateField.adjoin ℂ (Set.range z) = ⊤ := by
    apply top_unique
    rw [← top,IntermediateField.adjoin_le_iff]
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · simpa [one.2] using zmem i o
    · simpa [one.1] using zmem o j
  obtain ⟨P,deg,pos,he⟩ := affine_words_polynomial z (e.symm (o,o)) (by simp [z,one]) contains rank
  refine ⟨P,deg,pos,?_⟩
  filter_upwards [he] with k hk
  rw [biHilbert,segre_words x y e k]
  exact hk

end
end SquareFreeQuintic
