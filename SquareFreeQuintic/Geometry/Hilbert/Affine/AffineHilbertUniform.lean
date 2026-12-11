/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.Affine.AffineHilbertCells
import all SquareFreeQuintic.Geometry.Hilbert.Affine.AffineHilbertCells
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertCount

/-! Uniform finite-degree lower bounds for a moving affine base. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree MvPolynomial Module
open scoped Classical MonomialOrder
noncomputable section

private theorem affineTopCellCount {K : Type*} [Field K] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (s : Finset (Fin n →₀ ℕ)) (B : ℕ) (bound : ∀ a ∈ s, ∀ i, a i ≤ B)
    (normal : ∀ w, IdealNormal MonomialOrder.degLex J w ↔ ∀ a ∈ s, ¬ a ≤ w) :
    let S := affineMonomialCells s B
    let k := affineDimension J
    (↑(S.filter (fun c => (freeIndices c).card = k)).card : ℚ) = affineDegree J := by
  intro S k
  let p (c : Fin n → Fin (B+1)) := Polynomial.preHilbertPoly ℚ (freeIndices c).card (blockSum c)
  have hilb : coordinateHilbert J = ∑ c ∈ S, p c := affineHilbertCellPolynomial J s B bound normal
  have deg (c) (hc : c ∈ S) : (freeIndices c).card ≤ k := by
    have nonneg (d : Fin n → Fin (B+1)) (T : ℕ) (large : n*B ≤ T) : 0 ≤ (p d).eval (T:ℚ) := by
      have small := (affineCellWeight_le d).trans large
      dsimp only [p]
      rw [Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (small.trans (Nat.le_add_right _ _))]
      positivity
    have lower : ∀ᶠ T : ℕ in atTop, (p c).eval (T:ℚ) ≤ (coordinateHilbert J).eval (T:ℚ) :=
      (eventually_ge_atTop (n*B)).mono fun T ht => by
        rw [hilb,Polynomial.eval_finsetSum]
        exact single_le_sum (fun d _ => nonneg d T ht) hc
    have comparison := natDegree_le_of_eventually_nat_eval_bounds (p c) (coordinateHilbert J)
      ((eventually_ge_atTop (n*B)).mono (nonneg c)) lower
    simpa only [p,k,affineDimension,Polynomial.natDegree_preHilbertPoly] using comparison
  have coeff (c) (hc : c ∈ S) : (p c).coeff k =
      if (freeIndices c).card = k then ((k.factorial:ℕ):ℚ)⁻¹ else 0 := by
    by_cases eq : (freeIndices c).card = k
    · rw [ite_eq_left eq,← eq]
      exact Polynomial.coeff_preHilbertPoly_self ℚ (freeIndices c).card (blockSum c)
    · rw [ite_eq_right eq]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      dsimp only [p]
      rw [Polynomial.natDegree_preHilbertPoly]
      exact lt_of_le_of_ne (deg c hc) eq
  have sum : (coordinateHilbert J).coeff k =
      (↑(S.filter (fun c => (freeIndices c).card = k)).card : ℚ) * (k.factorial:ℚ)⁻¹ := by
    rw [hilb,Polynomial.finsetSum_coeff]
    rw [sum_congr rfl coeff,← sum_filter]
    simp [nsmul_eq_mul]
  change _ = (k.factorial:ℚ) * (coordinateHilbert J).coeff k
  rw [sum,← mul_assoc,mul_comm (k.factorial:ℚ),mul_assoc, mul_inv_cancel₀ (by positivity),mul_one]

private theorem affineTopCellCoordinateLt {n B k : ℕ} (s : Finset (Fin n →₀ ℕ))
    (c : Fin n → Fin (B+1)) (hc : c ∈ (affineMonomialCells s B).filter
      (fun c => (freeIndices c).card = k)) (j : Fin n) (hj : j ∉ freeIndices c) :
    (c j).val < ((affineMonomialCells s B).filter (fun c => (freeIndices c).card = k)).card := by
  let S := (affineMonomialCells s B).filter (fun c => (freeIndices c).card = k)
  let varies (t : Fin ((c j).val+1)) : Fin n → Fin (B+1) :=
    Function.update c j ⟨t.val,t.isLt.trans_le (Nat.succ_le_of_lt (c j).isLt)⟩
  have hb : (c j).val ≠ B := by simpa [freeIndices] using hj
  have le (t) (i : Fin n) : (varies t i).val ≤ (c i).val := by
    by_cases eq : i=j
    · subst i
      simpa [varies] using Nat.le_of_lt_succ t.isLt
    · simp [varies,Function.update_of_ne eq]
  have free (t) : freeIndices (varies t) = freeIndices c := by
    ext i
    by_cases eq : i=j
    · subst i
      have ht : t.val < B := (Nat.le_of_lt_succ t.isLt).trans_lt
        (lt_of_le_of_ne (Nat.le_of_lt_succ (c j).isLt) hb)
      simp [freeIndices,varies,hb,ht.ne]
    · simp [freeIndices,varies,Function.update_of_ne eq]
  let g (t : Fin ((c j).val+1)) : S := ⟨varies t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun a ha incl =>
    (mem_filter.mp (mem_filter.mp hc).1).2 a ha (fun i => (incl i).trans (le t i))⟩,
      (congrArg Finset.card (free t)).trans (mem_filter.mp hc).2⟩⟩
  have inj : Function.Injective g := by
    intro a b eq
    apply Fin.ext
    have h := congrArg (fun v : S => (v.val j).val) eq
    simpa [g,varies] using h
  exact Nat.lt_of_succ_le (by simpa only [Fintype.card_fin,Fintype.card_coe,S] using Fintype.card_le_of_injective g inj)

/-- A degree-e affine ideal has at least e independent translated
coordinate simplices. The shift depends only on the ambient dimension
and e, and works uniformly for all such ideals. -/
theorem boundedAffineHilbertLower {K : Type*} [Field K] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (e T : ℕ) (degree : affineDegree J = (e:ℚ)) (room : n*e ≤ T) :
    e*(T-n*e+affineDimension J).choose (affineDimension J) ≤
      finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap) := by
  obtain ⟨s,_,normal⟩ := ideal_normal_finite_obstructions MonomialOrder.degLex J
  let B := s.sup Finsupp.degree
  have bound (a : Fin n →₀ ℕ) (ha : a ∈ s) (i : Fin n) : a i ≤ B :=
    (Finsupp.le_degree i a).trans (Finset.le_sup (f := Finsupp.degree) ha)
  let k := affineDimension J
  let S := (affineMonomialCells s B).filter (fun c => (freeIndices c).card = k)
  have cells : S.card = e := by exact_mod_cast (affineTopCellCount J s B bound normal).trans degree
  let Y := simplexTuple k (T-n*e)
  let p (c : S) : ↥(freeIndices c.val) ≃ Fin k := Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using (mem_filter.mp c.property).2)
  have off (c : S) (i : Fin n) (hi : i ∉ freeIndices c.val) : (c.val i).val < e :=
    cells ▸ affineTopCellCoordinateLt s c.val c.property i hi
  let extra (c : S) (v : Y) (i : Fin n) := if hi : i ∈ freeIndices c.val then v.val (p c ⟨i,hi⟩) else 0
  let insert (c : S) (v : Y) (i : Fin n) :=
    (if i ∈ freeIndices c.val then e else (c.val i).val)+extra c v i
  have hs (c : S) (v : Y) : (∑ i, extra c v i) = ∑ j, v.val j := by
    rw [← sum_subset (freeIndices c.val).subset_univ (f := extra c v) (fun i _ hi => by simp [extra,hi]),← sum_coe_sort]
    calc
      _ = ∑ i : freeIndices c.val, v.val (p c i) := sum_congr rfl (fun i _ => by simp [extra,i.property])
      _ = _ := Equiv.sum_comp (p c) v.val
  have positive (c : S) (v : Y) (i : Fin n) : e ≤ insert c v i ↔ i ∈ freeIndices c.val := by
    by_cases hi : i ∈ freeIndices c.val
    · simp [insert,hi]
    · simp [insert,extra,hi,(off c i hi).not_ge]
  let lift (c : S) (v : Y) := Finsupp.equivFunOnFinite.symm (insert c v)
  have inside (c : S) (v : Y) : lift c v ∈ normalExponents s T := by
    apply (mem_normalExponents _ _ _).mpr
    constructor
    · change Finsupp.sum (lift c v) (fun _ x => x) ≤ T
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have upper : ∑ i, insert c v i ≤ ∑ i, (e+extra c v i) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ freeIndices c.val
        · simp [insert,hi]
        · exact Nat.add_le_add_right (by simpa [hi] using (off c i hi).le) _
      have eqn : (∑ i : Fin n, (e+extra c v i)) = n*e+∑ i, v.val i := by
        simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs,Nat.cast_id]
      rw [eqn] at upper
      have lo := (mem_simplexTuple v.val).mp v.property
      exact upper.trans (by omega)
    · intro a ha le
      apply (mem_filter.mp (mem_filter.mp c.property).1).2 a ha
      intro i
      have h := le i
      change a i ≤ insert c v i at h
      by_cases hi : i ∈ freeIndices c.val
      · have eq : (c.val i).val = B := by simpa [freeIndices] using hi
        rw [eq]
        exact bound a ha i
      · simpa [insert,extra,hi] using h
  let f (cv : S × Y) : ↥(normalExponents s T) := ⟨lift cv.1 cv.2,inside cv.1 cv.2⟩
  have inject : Function.Injective f := by
    rintro ⟨c,v⟩ ⟨d,w⟩ eq
    have ev (i : Fin n) : insert c v i = insert d w i :=
      congrArg (fun a : ↥(normalExponents s T) => a.val i) eq
    have free : freeIndices c.val = freeIndices d.val := by
      ext i
      rw [← positive c v i,← positive d w i,ev i]
    have same : c = d := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      by_cases hi : i ∈ freeIndices c.val
      · have left : (c.val i).val = B := by simpa [freeIndices] using hi
        have hd : i ∈ freeIndices d.val := free ▸ hi
        have right : (d.val i).val = B := by simpa [freeIndices] using hd
        exact left.trans right.symm
      · have hd : i ∉ freeIndices d.val := free ▸ hi
        simpa [insert,extra,hi,hd] using ev i
    subst d
    congr 1
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := (p c).surjective j
    have eqv := ev i.val
    simp only [insert,extra,ite_eq_left i.property,dite_eq_left i.property] at eqv
    exact Nat.add_left_cancel eqv
  have cards := Fintype.card_le_of_injective f inject
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,cells,card_simplexTuple] at cards
  have count : finrank K ((totalSpace T).map (Ideal.Quotient.mkₐ K J).toLinearMap) = (normalExponents s T).card := by
    rw [coordinate_hilbert_count, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro d
    simp only [mem_normalExponents,normal,and_comm]
  exact count.symm ▸ cards

end
end SquareFreeQuintic
