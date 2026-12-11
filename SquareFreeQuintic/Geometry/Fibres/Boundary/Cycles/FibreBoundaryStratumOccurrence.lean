/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryAffinePrimes
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryLocalChart

/-! Realization of the coordinate boundary primes on every eligible chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section

/-- Whether the affine coordinate survives on the complementary-support product. -/
def fibreBoundaryLiveLabel (S : Finset (Fin 5)) (p q : Fin 5) : Fin 4 ⊕ Fin 4 → Bool
  | .inl i => decide (p.succAbove i∈S)
  | .inr i => decide (q.succAbove i∉S)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem threeLive : ∀ (S : Finset (Fin 5)) (p q : Fin 5), p∈S → q∉S →
    (univ.filter (fun i => fibreBoundaryLiveLabel S p q i=true)).card=3 := by decide

/-- Prime of the coordinate product with base support S and opposite
support its complement, in the chart with pivots p and q. -/
def fibreBoundaryCoordinateProductPrime (S : Finset (Fin 5)) (p q : Fin 5)
    (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) : Ideal (MvPolynomial (Fin 8) ℂ) :=
  Ideal.span (X '' {k : Fin 8 | fibreBoundaryLiveLabel S p q (idx.symm k)=false})

/-- Every contained coordinate vertex or line gives a three-dimensional
prime of the actual affine incidence scheme. More generally, the clause
applies to every contained complementary-support product meeting this chart. -/
theorem fibreBoundaryCoordinateProductOccurs {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (θ : Fin 5 → ℂ) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (S : Finset (Fin 5)) (hp : p∈S) (hq : q∉S)
    (contains : fibreBoundaryContainsAt x p {i : Fin 4 | p.succAbove i∉S}) (d : ℕ) :
    let P := fibreBoundaryCoordinateProductPrime S p q idx
    P.IsPrime ∧ affineDimension P=3 ∧ fibreBoundaryAffineIncidenceIdeal x θ p q d idx ≤ P := by
  classical
  intro P
  let s := {k : Fin 8 | fibreBoundaryLiveLabel S p q (idx.symm k)=false}
  have prime : P.IsPrime := span_X_image_isPrime s
  have card : Fintype.card {i : Fin 8 // i∉s}=3 := by
    let U := univ.filter (fun i => fibreBoundaryLiveLabel S p q i=true)
    let f (i : U) : {k : Fin 8 // k∉s} := ⟨idx i,by
      simpa [s] using (mem_filter.mp i.property).2⟩
    have fi : Function.Injective f := fun _ _ eqn => Subtype.ext (idx.injective (congrArg Subtype.val eqn))
    have fs : Function.Surjective f := by
      rintro ⟨k,hk⟩
      obtain ⟨i,rfl⟩ := idx.surjective k
      refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
      simpa [s] using hk
    rw [←Fintype.card_congr (Equiv.ofBijective f ⟨fi,fs⟩),Fintype.card_coe]
    exact threeLive S p q hp hq
  have dim := hilbert_natDegree_eq_trdeg P (coordinateHilbert P) (coordinateHilbert_eventually P)
  have shape := (coordinateQuotient (k := ℂ) s).trdeg_eq
  change Algebra.trdeg ℂ (MvPolynomial (Fin 8) ℂ ⧸ P)=_ at shape
  have size : affineDimension P=3 := by
    change (coordinateHilbert P).natDegree=3
    have polyRank : Algebra.trdeg ℂ (MvPolynomial {i : Fin 8 // i∉s} ℂ) = 3 := by simp [MvPolynomial.trdeg_of_isDomain,card]
    exact_mod_cast dim.trans (shape.trans polyRank)
  refine ⟨prime,size,sup_le ?_ ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    refine contains.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,hi,rfl⟩
    change rename _ (X i)∈P
    rw [rename_X]
    exact Ideal.subset_span ⟨_,by simpa [s,fibreBoundaryLiveLabel] using hi,rfl⟩
  · let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
    let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
    let φ := aeval (R := ℂ) (if d=2 then Sum.elim Y Z else Sum.elim Z Y)
    have vanish (i : Fin 5) : Y i∈P ∨ Z i∈P := by
      by_cases h : i∈S
      · right
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠q from fun eqn => hq (eqn ▸ h))
        rw [show Z (q.succAbove j)=X (idx (.inr j)) from Fin.insertNth_apply_succAbove ..]
        exact Ideal.subset_span ⟨_,by simpa [s,fibreBoundaryLiveLabel] using h,rfl⟩
      · left
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠p from fun eqn => h (eqn ▸ hp))
        rw [show Y (p.succAbove j)=X (idx (.inl j)) from Fin.insertNth_apply_succAbove ..]
        exact Ideal.subset_span ⟨_,by simpa [s,fibreBoundaryLiveLabel] using h,rfl⟩
    have each (i) : φ (productCoordinate i)∈P := by
      by_cases hd : d=2
      · simp only [φ,ite_eq_left hd,productCoordinate,map_mul,map_pow,aeval_X,Sum.elim_inl,Sum.elim_inr]
        exact (vanish i).elim (fun h => P.mul_mem_right _ (P.pow_mem_of_mem h _ (by decide))) (P.mul_mem_left _)
      · simp only [φ,ite_eq_right hd,productCoordinate,map_mul,map_pow,aeval_X,Sum.elim_inl,Sum.elim_inr]
        exact (vanish i).elim (P.mul_mem_left _) (fun h => P.mul_mem_right _ (P.pow_mem_of_mem h _ (by decide)))
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨c,_,_,rfl⟩
    change φ (∑ i,C (c i)*productCoordinate i)∈P
    rw [map_sum]
    exact P.sum_mem fun i _ => (map_mul φ _ _) ▸ P.mul_mem_left _ (each i)

end
end SquareFreeQuintic
