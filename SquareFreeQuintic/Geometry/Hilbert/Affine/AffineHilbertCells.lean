/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertCount
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.DegreeBudgets

/-! Standard monomials in the affine total-degree filtration. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree MvPolynomial Module
open scoped Classical MonomialOrder
noncomputable section

private def affineMonomialCells {n : ℕ} (s : Finset (Fin n →₀ ℕ)) (B : ℕ) :
    Finset (Fin n → Fin (B+1)) :=
  univ.filter (fun c => ∀ a ∈ s, ¬ ∀ i, a i ≤ (c i).val)

private def affineCellBox {n B : ℕ} (c : Fin n → Fin (B+1)) (T : ℕ) :
    Finset (Fin n →₀ ℕ) :=
  (simplexExponents n T).filter (fun w => capped B (fun i => w i) = c)

private theorem affineCellWeight_le {n B : ℕ} (c : Fin n → Fin (B+1)) :
    blockSum c ≤ n*B := by
  exact (sum_le_sum (fun i _ => Nat.le_of_lt_succ (c i).isLt)).trans_eq (by simp)

private theorem affineCellBox_card {n B : ℕ} (c : Fin n → Fin (B+1)) (T : ℕ)
    (large : blockSum c ≤ T) :
    (affineCellBox c T).card = (T - blockSum c + (freeIndices c).card).choose (freeIndices c).card := by
  let I := freeIndices c
  let e := Finset.equivFin I
  let extra (v : Fin I.card → ℕ) (i : Fin n) : ℕ := if hi : i ∈ I then v (e ⟨i,hi⟩) else 0
  have sumextra (v : Fin I.card → ℕ) : ∑ i, extra v i = ∑ i, v i := by
    rw [← sum_subset I.subset_univ (f := extra v) (fun i _ hi => by simp [extra,hi]),← sum_coe_sort]
    calc
      _ = ∑ i : I, v (e i) := sum_congr rfl (fun i _ => by simp [extra,i.property])
      _ = _ := Equiv.sum_comp e v
  have free (i : Fin n) : i ∈ I ↔ (c i).val = B := by simp [I,freeIndices]
  let lift (v : Fin I.card → ℕ) := Finsupp.equivFunOnFinite.symm (fun i => (c i).val + extra v i)
  have sumLift (v : Fin I.card → ℕ) : (lift v).degree = blockSum c + ∑ i, v i := by
    change Finsupp.sum (lift v) (fun _ x => x) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ i, ((c i).val + extra v i)) = _
    rw [sum_add_distrib,sumextra]
  have capp (v : Fin I.card → ℕ) : capped B (fun i => lift v i) = c := by
    funext i
    apply Fin.ext
    change min ((c i).val + extra v i) B = (c i).val
    by_cases hi : i ∈ I
    · rw [(free i).mp hi]
      exact min_eq_right (Nat.le_add_right _ _)
    · simpa only [extra,dite_eq_right hi,add_zero] using min_eq_left (Nat.le_of_lt_succ (c i).isLt)
  rw [← card_simplexTuple]
  symm
  apply Finset.card_bij (fun v _ => lift v)
  · intro v hv
    exact mem_filter.mpr ⟨(mem_simplexExponents (lift v)).mpr (by
      rw [sumLift]
      have bound := (mem_simplexTuple v).mp hv
      omega),capp v⟩
  · intro v _ w _ eqn
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    have eq := DFunLike.congr_fun eqn i.val
    change (c i.val).val + extra v i.val = (c i.val).val + extra w i.val at eq
    simpa only [extra,dite_eq_left i.property,add_right_inj] using eq
  · intro w hw
    obtain ⟨small,cap⟩ := mem_filter.mp hw
    let v (j : Fin I.card) : ℕ := w (e.symm j).val-(c (e.symm j).val).val
    have liftEq : lift v = w := by
      ext i
      have eq := congrArg (fun f : Fin n → Fin (B+1) => (f i).val) cap
      change min (w i) B = (c i).val at eq
      change (c i).val + extra v i = w i
      by_cases hi : i ∈ I
      · have hi' : (c i).val ≤ w i := by rw [← eq]; exact min_le_left _ _
        simpa only [extra,dite_eq_left hi,v,Equiv.symm_apply_apply] using
          (Nat.add_sub_of_le hi' : (c i).val + (w i-(c i).val) = w i)
      · have below : (c i).val < B := lt_of_le_of_ne (Nat.le_of_lt_succ (c i).isLt) (mt (free i).mpr hi)
        simp only [extra,dite_eq_right hi,add_zero]
        omega
    refine ⟨v,(mem_simplexTuple v).mpr ?_,liftEq⟩
    have le := (mem_simplexExponents w).mp small
    rw [← liftEq,sumLift] at le
    omega

private theorem affineCappedAdmissible {n B : ℕ} (s : Finset (Fin n →₀ ℕ))
    (bound : ∀ a ∈ s, ∀ i, a i ≤ B) (w : Fin n →₀ ℕ) :
    capped B (fun i => w i) ∈ affineMonomialCells s B ↔ ∀ a ∈ s, ¬ a ≤ w := by
  simp only [affineMonomialCells, mem_filter, mem_univ, true_and]
  apply forall₂_congr
  intro a ha
  apply not_congr
  change (∀ i, a i ≤ min (w i) B) ↔ a ≤ w
  simp only [le_min_iff,Finsupp.le_def]
  exact ⟨fun h i => (h i).1,fun h i => ⟨h i,bound a ha i⟩⟩

private theorem affineMonomialCells_card {n B : ℕ} (s : Finset (Fin n →₀ ℕ))
    (bound : ∀ a ∈ s, ∀ i, a i ≤ B) (T : ℕ) (large : n*B ≤ T) :
    (normalExponents s T).card =
      ∑ c ∈ affineMonomialCells s B, (T-blockSum c+(freeIndices c).card).choose (freeIndices c).card := by
  have cover : normalExponents s T = (affineMonomialCells s B).biUnion (fun c => affineCellBox c T) := by
    ext w
    simp only [mem_normalExponents,mem_biUnion,affineCellBox,mem_filter,mem_simplexExponents]
    constructor
    · intro ⟨small,admissible⟩
      exact ⟨_,(affineCappedAdmissible s bound w).mpr admissible,small,rfl⟩
    · rintro ⟨c,mem,small,eqn⟩
      exact ⟨small,(affineCappedAdmissible s bound w).mp (eqn.symm ▸ mem)⟩
  rw [cover,card_biUnion]
  · exact sum_congr rfl (fun c _ => affineCellBox_card c T ((affineCellWeight_le c).trans large))
  · rintro c _ d _ ne
    apply disjoint_left.mpr
    intro w hc hd
    exact ne ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)

/-- The affine Hilbert polynomial counts disjoint cells of normal monomials.
Each cell contributes a shifted binomial, with degree given by the number
of its free coordinates. -/
private theorem affineHilbertCellPolynomial {K : Type*} [Field K] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (s : Finset (Fin n →₀ ℕ)) (B : ℕ) (bound : ∀ a ∈ s, ∀ i, a i ≤ B)
    (normal : ∀ w, IdealNormal MonomialOrder.degLex J w ↔ ∀ a ∈ s, ¬ a ≤ w) :
    coordinateHilbert J = ∑ c ∈ affineMonomialCells s B,
      Polynomial.preHilbertPoly ℚ (freeIndices c).card (blockSum c) := by
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually J,eventually_ge_atTop (n*B)] with T ht large
  rw [← ht,Polynomial.eval_finsetSum]
  have count : finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap) = (normalExponents s T).card := by
    rw [coordinate_hilbert_count, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro d
    simp only [mem_normalExponents,normal,and_comm]
  rw [count,affineMonomialCells_card s bound T large,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  have small := (affineCellWeight_le c).trans large
  rw [Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (small.trans (Nat.le_add_right _ _))]
  congr 2; omega

end
end SquareFreeQuintic
