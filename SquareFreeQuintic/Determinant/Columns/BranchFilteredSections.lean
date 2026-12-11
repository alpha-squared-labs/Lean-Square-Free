/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.FilteredSectionBasis
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
public import SquareFreeQuintic.Determinant.Columns.JetMargin

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule MvPolynomial
noncomputable section
open scoped Classical

/-- Polynomial representative of the residual pure coordinate monomial. -/
def filteredSectionMonomial {h A B : ℕ} (e : FilteredSectionIndex h A B) : BiPoly h :=
  monomial (Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (e.2.1 i).val) (fun i => (e.2.2 i).val))) 1

/-- Every label in the finite menu gives an actual polynomial of the
prescribed bidegree, before specializing to any branch. -/
theorem filteredSectionDegree {h A B : ℕ} (θ : Fin h → ℂ) (o j : Fin h)
    (e : FilteredSectionIndex h A B) (he : e ∈ filteredSectionMenu h A B) :
    bidegree ((pairedBoundarySection θ o j)^e.1.val*filteredSectionMonomial e) A B := by
  let I := ∑ i, (e.2.1 i).val
  let J := ∑ i, (e.2.2 i).val
  have residual : bidegree (filteredSectionMonomial e) I J := by
    intro m hm
    obtain rfl := mem_singleton.mp (support_monomial_subset hm)
    exact ⟨rfl,rfl⟩
  have prod (i : Fin h) : productCoordinate i ∈ coneDegreeSpace h (2,1) :=
    ((isWeightedHomogeneous_X ℂ coneBlockWeight (.inl i)).pow 2).mul (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr i))
  have bound : IsWeightedHomogeneous coneBlockWeight (pairedBoundarySection θ o j) ((2,1) : ℤ × ℤ) :=
    (((coneDegreeSpace h (2,1)).sub_mem (prod j) (prod o)) : IsWeightedHomogeneous _ _ _).C_mul _
  have cut := (bound.pow e.1.val).mul ((bidegree_iff_coneWeight _).mp residual : IsWeightedHomogeneous _ _ _)
  have dims : 2*e.1.val+I=A ∧ e.1.val+J=B := (mem_filter.mp he).2
  apply (bidegree_iff_coneWeight _).mpr
  change IsWeightedHomogeneous _ _ _
  convert cut using 1
  ext <;> simp <;> omega

private theorem filteredSectionEval {h A B : ℕ} {K : Type*} [Field K] [Algebra ℂ K] (a b : Fin h → K)
    (Z : BiPoly h) (e : FilteredSectionIndex h A B) :
    aeval (Sum.elim a b) (Z^e.1.val*filteredSectionMonomial e) =
      filteredSectionValue a b (aeval (Sum.elim a b) Z) e := by
  simp [filteredSectionValue,filteredSectionMonomial,aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type,prod_mul_distrib]

/-- Uniform finite menu of genuine conjugate polynomials for the adapted
basis. This holds on the full five-coordinate branch and on any paired
projection retaining two distinct roots. The chosen subset can vary
with the branch; the degree and the available indices are fixed. -/
theorem branchFilteredSectionBasis {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) {h : ℕ}
    (idx : Fin h ↪ Fin 5) (o j : Fin h) (diff : o ≠ j) (A B : ℕ) :
    let a := D.a ∘ idx
    let b := D.b ∘ idx
    let L := pairedBoundarySection (D.θ ∘ idx) o j
    let P := fun e : FilteredSectionIndex h A B => L^e.1.val*filteredSectionMonomial e
    let v := fun e => aeval (Sum.elim a b) (P e)
    ∃ T ⊆ filteredSectionMenu h A B, LinearIndepOn ℂ v (T : Set _) ∧
      (∀ e ∈ T, bidegree (P e) A B) ∧ T.card = biHilbert a b A B ∧
      span ℂ (v '' (T : Set _)) = span ℂ (biMonomialValues a b A B) ∧
      (∀ k ≤ min (A/2) B, (T.filter (fun e => k ≤ e.1.val)).card = biHilbert a b (A-2*k) (B-k)) ∧
      (∑ e ∈ T, e.1.val) = ∑ k ∈ Icc 1 (min (A/2) B), biHilbert a b (A-2*k) (B-k) := by
  intro a b L P v
  let c := algebraMap ℂ K
  let ev : BiPoly h →ₐ[ℂ] K := aeval (Sum.elim a b)
  let δ := (D.θ (idx o)-D.θ (idx j))
  have δnz : δ ≠ 0 := sub_ne_zero.mpr (D.distinct.ne (idx.injective.ne diff))
  have cnz : c δ ≠ 0 := (map_ne_zero_iff c c.injective).mpr δnz
  have val : ev L = c δ⁻¹*((a j)^2*b j-(a o)^2*b o) := by
    simp [ev,L,pairedBoundarySection,productCoordinate,δ,c]
  have nz : ev L ≠ 0 := by
    rw [val,map_inv₀]
    apply mul_ne_zero (inv_ne_zero cnz)
    have inc (i) : (D.n-c (D.θ 0))*((a i)^2*b i) = D.n-c (D.θ (idx i)) := by
      simpa [a,b,c,mul_assoc] using D.incidence (idx i)
    intro eqn
    have same := congrArg (fun x => (D.n-c (D.θ 0))*x) (sub_eq_zero.mp eqn)
    change _*((a j)^2*b j) = _*((a o)^2*b o) at same
    rw [inc j,inc o] at same
    exact (D.distinct.ne (idx.injective.ne diff)) (c.injective (by linear_combination same))
  have member : ev L ∈ span ℂ (biMonomialValues a b 2 1) := by
    rw [val,biMonomialSpanPowers,pow_one,← Algebra.smul_def]
    let U := span ℂ (Set.range a)
    let V := span ℂ (Set.range b)
    have prod (i) : (a i)^2*b i ∈ U^2*V := Submodule.mul_mem_mul
      (U.pow_mem_pow (subset_span ⟨i,rfl⟩) 2) (show b i ∈ V from subset_span ⟨i,rfl⟩)
    exact (U^2*V).smul_mem _ ((U^2*V).sub_mem (prod j) (prod o))
  have eVal : v = filteredSectionValue (A := A) (B := B) a b (ev L) := funext (filteredSectionEval a b L)
  obtain ⟨T,sub,ind,card,sp,layers,orders⟩ := filteredSectionBasis a b (ev L) nz member A B
  exact ⟨T,sub,eVal ▸ ind,fun e he => filteredSectionDegree _ _ _ _ (sub he),card,eVal ▸ sp,layers,orders⟩

/-- For every sufficiently large bidegree on a fixed ray, an
adapted polynomial basis satisfies the determinant inequality
with its actual cardinality and sum of column orders. -/
theorem branchFilteredJetMargin {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (r : ℕ) (hr : 0 < r) (rank : Algebra.trdeg ℂ K = r) :
    ∃ d, MixedDegrees D r d ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ h ξ w Dξ ρ : ℝ,
      ξ < 1 → 0 < w → 0 < Dξ →
      let t := (b : ℝ)/a
      let V := mixedVolume r d 1 t
      let q := 1/(r:ℝ)
      let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
      jointThreshold r V h ξ (filtrationMean (mixedVolume r d) t) w Dξ < ρ →
      ∀ᶠ m : ℕ in Filter.atTop, let A := m*a; let B := m*b
        let L := pairedBoundarySection D.θ 0 1
        let P := fun e : FilteredSectionIndex 5 A B => L^e.1.val*filteredSectionMonomial e
        let v := fun e => aeval (Sum.elim D.a D.b) (P e)
        ∃ T ⊆ filteredSectionMenu 5 A B, LinearIndepOn ℂ v (T : Set _) ∧
          span ℂ (v '' (T : Set _)) = span ℂ (biMonomialValues D.a D.b A B) ∧
          (∀ e ∈ T, bidegree (P e) A B) ∧
          (T.card:ℝ)*A*h-ξ*(∑ e ∈ T, (e.1.val:ℝ)) -
            ((c⁻¹)^q*(T.card:ℝ)^(q+1)/(q+1)-(T.card:ℝ)*((r:ℝ)*w+(1-ξ)+2)) <
              ρ*(monomialWeight r T.card : ℝ) := by
  obtain ⟨d,mixed,cut⟩ := branchJetCuttingMargin D r hr rank
  refine ⟨d,mixed,?_⟩
  intro a b ha hb h ξ w Dξ ρ small wp dp t V q c strict
  filter_upwards [cut a b ha hb h ξ w Dξ ρ small wp dp strict] with m estimate
  let A := m*a
  let B := m*b
  obtain ⟨T,sub,ind,poly,card,sp,_,orders⟩ := branchFilteredSectionBasis D (Function.Embedding.refl _) 0 1
    (by decide) A B
  refine ⟨T,sub,ind,sp,poly,?_⟩
  change T.card = biHilbert D.a D.b A B at card
  change (∑ e ∈ T, e.1.val) = ∑ k ∈ Icc 1 (min (A/2) B), biHilbert D.a D.b (A-2*k) (B-k) at orders
  rw [← Nat.cast_sum,orders,Nat.cast_sum,card]
  exact estimate

end
end SquareFreeQuintic
