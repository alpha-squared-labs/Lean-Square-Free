/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.PairedFiltration
public import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule
noncomputable section
open scoped Classical

/-- Select columns from a finite menu, retaining a basis at every weight
threshold. Starting with the deepest layer allows every chosen column to
be used unchanged in each lower layer. -/
theorem filteredColumnBasis {ι V : Type*} [AddCommGroup V] [Module ℂ V] (E : Finset ι)
    (v : ι → V) (w : ι → ℕ) (N : ℕ) (bounded : ∀ i ∈ E, w i ≤ N) :
    ∃ b ⊆ E, LinearIndepOn ℂ v (b : Set ι) ∧
      (∀ k, (b.filter (fun i => k ≤ w i)).card =
        Module.finrank ℂ (span ℂ (v '' {i ∈ (E : Set ι) | k ≤ w i}))) ∧
      (∑ i ∈ b, w i) = ∑ k ∈ Icc 1 N, Module.finrank ℂ (span ℂ (v '' {i ∈ (E : Set ι) | k ≤ w i})) ∧
      (∀ k, span ℂ (v '' {i ∈ (b : Set ι) | k ≤ w i}) = span ℂ (v '' {i ∈ (E : Set ι) | k ≤ w i})) := by
  let level (s : Set ι) (k : ℕ) := {i ∈ s | k ≤ w i}
  have mono {s t : Set ι} {k m : ℕ} (sub : s ⊆ t) (km : k ≤ m) :
      level s m ⊆ level t k := fun _ h => ⟨sub h.1,km.trans h.2⟩
  have build (n k : ℕ) (eqn : k+n=N+1) : ∃ b ⊆ level E k, LinearIndepOn ℂ v b ∧
      ∀ t, k ≤ t → span ℂ (v '' level b t) = span ℂ (v '' level E t) := by
    induction n generalizing k with
    | zero =>
      refine ⟨∅,Set.empty_subset _,linearIndepOn_empty ..,?_⟩
      intro t kt
      have emp : level E t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := bounded i hi.1
        have := hi.2
        omega
      simp [emp,level]
    | succ n ih =>
      obtain ⟨b,sub,ind,sp⟩ := ih (k+1) (by omega)
      obtain ⟨b',sub',inc,full,ind'⟩ := exists_linearIndepOn_extension ind
        (sub.trans (mono (Set.Subset.rfl) (Nat.le_succ k)))
      refine ⟨b',sub',ind',?_⟩
      intro t kt
      apply le_antisymm (span_mono (Set.image_mono (mono (fun i hi => (sub' hi).1) le_rfl))) ?_
      by_cases eq : k=t
      · subst t
        have same : level b' k = b' := Set.ext fun i => ⟨fun h => h.1,fun h => ⟨h,(sub' h).2⟩⟩
        rw [same]
        exact span_le.mpr full
      · rw [← sp t (by omega)]
        exact span_mono (Set.image_mono (mono inc le_rfl))
  obtain ⟨b,sub,ind,sp⟩ := build (N+1) 0 (by omega)
  have be : b ⊆ E := fun i h => (sub h).1
  have bf := E.finite_toSet.subset be
  let B := bf.toFinset
  have bcoe : (B : Set ι) = b := bf.coe_toFinset
  have dim (k : ℕ) : (B.filter (fun i => k ≤ w i)).card =
      Module.finrank ℂ (span ℂ (v '' level E k)) := by
    let T := B.filter (fun i => k ≤ w i)
    have tcoe : (T : Set ι) = level b k := by ext i; simp [T,level,← bcoe]
    have li : LinearIndepOn ℂ v (T : Set ι) := ind.mono (fun i hi => (tcoe ▸ hi : i ∈ level b k).1)
    rw [← sp k (Nat.zero_le k),← tcoe,Set.image_eq_range,finrank_span_eq_card li]
    simp [T]
  refine ⟨B,fun i hi => be (by rwa [← bcoe]),by rwa [bcoe],dim,?_,fun k => by rw [bcoe]; exact sp k (Nat.zero_le k)⟩
  change _ = ∑ k ∈ Icc 1 N, Module.finrank ℂ (span ℂ (v '' level E k))
  simp_rw [← dim,Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hN := bounded i (be (by rwa [← bcoe]))
  rw [← Finset.card_filter,show (Icc 1 N).filter (fun k => k ≤ w i) = Icc 1 (w i) by
    ext k; simp only [mem_filter,mem_Icc]; omega,Nat.card_Icc]
  omega

/-- Order and exponent vectors for a boundary power times a residual
coordinate monomial. All three bounds are independent of the branch. -/
abbrev FilteredSectionIndex (h A B : ℕ) :=
  Fin (min (A/2) B+1) × (Fin h → Fin (A+1)) × (Fin h → Fin (B+1))

def filteredSectionMenu (h A B : ℕ) : Finset (FilteredSectionIndex h A B) :=
  univ.filter fun e => 2*e.1.val+(∑ i, (e.2.1 i).val) = A ∧ e.1.val+(∑ i, (e.2.2 i).val) = B

def filteredSectionValue {K : Type*} [CommSemiring K] {h A B : ℕ} (a b : Fin h → K) (L : K)
    (e : FilteredSectionIndex h A B) : K :=
  L^e.1.val * ∏ i, a i^(e.2.1 i).val*b i^(e.2.2 i).val

/-- The span of all columns with at least k boundary factors equals the
image of the entire residual bidegree under multiplication by L₀^k. -/
theorem filteredSectionLayer {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ} (a b : Fin h → K)
    (L : K) (member : L ∈ span ℂ (biMonomialValues a b 2 1)) (A B k : ℕ) (hk : k ≤ min (A/2) B) :
    span ℂ (filteredSectionValue (A := A) (B := B) a b L '' {e ∈ (filteredSectionMenu h A B : Set _) | k ≤ e.1.val}) =
      (span ℂ (biMonomialValues a b (A-2*k) (B-k))).map (LinearMap.mulLeft ℂ (L^k)) := by
  let U := span ℂ (Set.range a)
  let V := span ℂ (Set.range b)
  have lm : L ∈ U^2*V := by simpa [biMonomialSpanPowers,U,V] using member
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨e,⟨em,ke⟩,rfl⟩
    have eqs : 2*e.1.val+(∑ i, (e.2.1 i).val)=A ∧ e.1.val+(∑ i, (e.2.2 i).val)=B := (mem_filter.mp em).2
    let v := ∏ i, a i^(e.2.1 i).val*b i^(e.2.2 i).val
    have vm : v ∈ U^(A-2*e.1.val)*V^(B-e.1.val) := by
      rw [show U^(A-2*e.1.val)*V^(B-e.1.val) = span ℂ (biMonomialValues a b (A-2*e.1.val) (B-e.1.val)) from
        (biMonomialSpanPowers ..).symm]
      exact subset_span ⟨_,_,by omega,by omega,rfl⟩
    have all := Submodule.mul_mem_mul ((U^2*V).pow_mem_pow lm (e.1.val-k)) vm
    have piece : (U^2*V)^(e.1.val-k)*(U^(A-2*e.1.val)*V^(B-e.1.val)) = U^(A-2*k)*V^(B-k) := by
      rw [mul_pow,← pow_mul,mul_mul_mul_comm,← pow_add,← pow_add]
      congr 2 <;> omega
    rw [piece] at all
    refine ⟨L^(e.1.val-k)*v,?_,?_⟩
    · change L^(e.1.val-k)*v ∈ span ℂ (biMonomialValues a b (A-2*k) (B-k))
      rw [biMonomialSpanPowers]; exact all
    change L^k*(L^(e.1.val-k)*v) = L^e.1.val*v
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ke]
  · rw [Submodule.map_span]
    apply span_mono
    rintro _ ⟨v,⟨I,J,hi,hj,rfl⟩,rfl⟩
    have ub (f : Fin h → ℕ) (i : Fin h) : f i ≤ ∑ j, f j :=
      single_le_sum_of_canonicallyOrdered (mem_univ i)
    let e : FilteredSectionIndex h A B := (⟨k,by omega⟩, fun i => ⟨I i,by have := ub I i; omega⟩,
      fun i => ⟨J i,by have := ub J i; omega⟩)
    refine ⟨e,⟨mem_filter.mpr ⟨mem_univ _,?_⟩,le_rfl⟩,rfl⟩
    change 2*k+(∑ i,I i)=A ∧ k+(∑ i,J i)=B
    have l := hk.trans (min_le_left ..)
    have m := hk.trans (min_le_right ..)
    omega

/-- A single independent subset of the finite monomial menu realizes
all the Hilbert numbers at once, including the two terminal axes.
The sum of its actual column orders is the finite filtration sum. -/
theorem filteredSectionBasis {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ} (a b : Fin h → K)
    (L : K) (nz : L ≠ 0) (member : L ∈ span ℂ (biMonomialValues a b 2 1)) (A B : ℕ) :
    ∃ T ⊆ filteredSectionMenu h A B, LinearIndepOn ℂ (filteredSectionValue (A := A) (B := B) a b L) (T : Set _) ∧
      T.card = biHilbert a b A B ∧
      span ℂ (filteredSectionValue (A := A) (B := B) a b L '' (T : Set _)) = span ℂ (biMonomialValues a b A B) ∧
      (∀ k ≤ min (A/2) B, (T.filter (fun e => k ≤ e.1.val)).card = biHilbert a b (A-2*k) (B-k)) ∧
      (∑ e ∈ T, e.1.val) = ∑ k ∈ Icc 1 (min (A/2) B), biHilbert a b (A-2*k) (B-k) := by
  let E := filteredSectionMenu h A B
  let v := filteredSectionValue (A := A) (B := B) a b L
  obtain ⟨T,sub,ind,counts,orders,sp⟩ := filteredColumnBasis E v (fun e => e.1.val) (min (A/2) B)
    (fun e _ => Nat.le_of_lt_succ e.1.isLt)
  have dim (k : ℕ) (hk : k ≤ min (A/2) B) : Module.finrank ℂ (span ℂ (v '' {e ∈ (E : Set _) | k ≤ e.1.val})) =
      biHilbert a b (A-2*k) (B-k) := by
    rw [filteredSectionLayer a b L member A B k hk]
    exact (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ (L^k)) (mul_right_injective₀ (pow_ne_zero k nz)) _).finrank_eq.symm
  have count (k) (hk : k ≤ min (A/2) B) := (counts k).trans (dim k hk)
  refine ⟨T,sub,ind,by simpa using count 0 (Nat.zero_le _),?_,count,orders.trans ?_⟩
  · have lay := (sp 0).trans (filteredSectionLayer a b L member A B 0 (Nat.zero_le _))
    simpa [v,LinearMap.mulLeft_one] using lay
  · exact sum_congr rfl fun k hk => dim k (mem_Icc.mp hk).2

end
end SquareFreeQuintic
