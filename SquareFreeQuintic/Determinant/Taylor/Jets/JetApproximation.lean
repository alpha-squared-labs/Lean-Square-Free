/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.WeightedTaylor
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix
noncomputable section
open scoped Classical

private theorem product_entry_bound {α β δ : Type*} [Fintype β] (A : Matrix α β ℂ) (B : Matrix β δ ℂ)
    (a b : ℝ) (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (pa : 0 ≤ a) (i j) :
    ‖(A*B) i j‖ ≤ Fintype.card β*(a*b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : β, a*b := sum_le_sum fun k _ => by
      rw [norm_mul]; exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) pa
    _ = _ := by simp

/-- Eliminate the Taylor coefficients corresponding to one fixed invertible
minor. A small evaluation of every truncated relation gives a low-rank
approximant. All constants and both finite dimensions are explicit. -/
theorem jetApproximationOfMinor {α β δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype δ]
    (R : Matrix α β ℂ) (pick : α ↪ β) (I : Matrix α α ℂ) (E : Matrix δ β ℂ) (J : Matrix β δ ℂ)
    (M : Matrix δ δ ℂ) (C H ε η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (inv : (R.submatrix id pick)*I = 1)
    (bounded : ∀ i j, ‖I i j‖ ≤ C) (jets : ∀ i j, ‖J i j‖ ≤ H)
    (truncated : ∀ i j, ‖M i j-(E*J) i j‖ ≤ ε)
    (relation : ∀ i j, ‖(E*R.transpose) i j‖ ≤ η) :
    ∃ B : Matrix δ δ ℂ, B.rank ≤ Fintype.card β-Fintype.card α ∧
      ∀ i j, ‖M i j-B i j‖ ≤ ε + Fintype.card α*(η*(Fintype.card α*(C*H))) := by
  classical
  let A := R.submatrix id pick
  let L := I.transpose * J.submatrix pick id
  let J' := J-R.transpose*L
  have iden : A.transpose * I.transpose = 1 := by
    have rev : I*A=1 := mul_eq_one_comm.mp inv
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose rev
  have eliminated (a : α) : J'.row (pick a) = 0 := by
    have row : A.transpose * L = J.submatrix pick id := by
      dsimp only [L]
      rw [← Matrix.mul_assoc,iden,Matrix.one_mul]
    funext j
    have entry := congrFun (congrFun row a) j
    change J (pick a) j - (A.transpose * L) a j = 0
    exact sub_eq_zero.mpr entry.symm
  let keep := (Set.range pick)ᶜ
  let rows := fun b : keep => J'.row b.val
  have spanle : Submodule.span ℂ (Set.range J'.row) ≤ Submodule.span ℂ (Set.range rows) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    by_cases mem : b ∈ Set.range pick
    · obtain ⟨a,rfl⟩ := mem
      rw [eliminated]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨(⟨b,mem⟩ : ↥keep),rfl⟩
  refine ⟨E*J',?_ ,?_⟩
  · apply (Matrix.rank_mul_le_right E J').trans
    rw [← J'.finrank_span_range_row]
    apply (Submodule.finrank_mono spanle).trans
    apply (finrank_range_le_card (R := ℂ) rows).trans
    change Fintype.card ↥(Set.range pick)ᶜ ≤ _
    rw [Fintype.card_compl_set,Fintype.card_range pick]
  · have hL := product_entry_bound I.transpose (J.submatrix pick id) C H (fun i j => bounded j i)
      (fun i j => jets (pick i) j) hC
    have hrem := product_entry_bound (E*R.transpose) L η _ relation hL hη
    intro i j
    have eqn : M i j - (E*J') i j = (M i j-(E*J) i j) + ((E*R.transpose)*L) i j := by
      simp only [J',Matrix.mul_sub,Matrix.sub_apply,Matrix.mul_assoc]
      ring
    rw [eqn]
    exact (norm_add_le ..).trans (add_le_add (truncated i j) (hrem i j))

/-- Without a relation the Taylor approximant factors through all monomials
of weight below Z. The same projected evaluation supplies the column errors
for the relation case. -/
theorem weightedFreeApproximation {σ δ : Type*} [Fintype σ] [Fintype δ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (Z : ℝ) (G : δ → MvPowerSeries σ ℂ) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (H₁ : ℝ)
    (columns : ∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H₁)
    (X : ℝ) (hX : 1 ≤ X) (z : δ → σ → ℂ) (box : ∀ j i, ‖z j i‖ ≤ R i*X^(-w i)) :
    let T := jetExponents w Z
    let E : Matrix δ T ℂ := fun j m => ∏ i, z j i^(m.val i)
    let J : Matrix T δ ℂ := fun m j => (G j).coeff m.val
    (E*J).rank ≤ T.card ∧ ∀ i j, ‖(∑' m, taylorTerm (G j) (z i) m)-(E*J) i j‖ ≤ H₁*X^(-Z) := by
  intro T E J
  constructor
  · simpa only [Fintype.card_coe] using (Matrix.rank_mul_le_left E J).trans E.rank_le_card_width
  · intro i j
    have eqn : (E*J) i j = ∑ m ∈ T, taylorTerm (G j) (z i) m := by
      rw [Matrix.mul_apply,← sum_attach T]
      apply sum_congr rfl
      intro m _
      exact mul_comm ..
    rw [eqn]
    exact (weightedTaylorRemainder w hw (G j) R pos H₁ (columns j).1 (columns j).2 X Z hX (z i) (box i)).2

/-- Evaluate actual convergent Taylor columns at zeros of the relation. A
uniform bound on its chosen inverse minor, on the finitely many column jets
and on the coefficient masses suffices for an O(X^(-Z)) entrywise error. -/
theorem weightedApproximationAtZeros {σ δ : Type*} [Fintype σ] [Fintype δ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (D Z : ℝ) (F : MvPowerSeries σ ℂ) (G : δ → MvPowerSeries σ ℂ) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i)
    (C H H₀ H₁ : ℝ) (hC : 0 ≤ C) (hH₀ : 0 ≤ H₀)
    (summable : Summable (taylorMajorant F R)) (mass : (∑' m, taylorMajorant F R m) ≤ H₀)
    (columns : ∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H₁)
    (jets : ∀ j, ∀ m ∈ jetExponents w Z, ‖(G j).coeff m‖ ≤ H)
    (pick : ↥(jetExponents w (Z-D)) ↪ ↥(jetExponents w Z))
    (inv : let A := (weightedJetMatrix w D Z F).submatrix id pick; A*A⁻¹ = 1)
    (bounded : ∀ i j, ‖((weightedJetMatrix w D Z F).submatrix id pick)⁻¹ i j‖ ≤ C)
    (X : ℝ) (hX : 1 ≤ X) (z : δ → σ → ℂ) (box : ∀ j i, ‖z j i‖ ≤ R i*X^(-w i))
    (root : ∀ j, (∑' m, taylorTerm F (z j) m) = 0) :
    let S := jetExponents w (Z-D)
    let T := jetExponents w Z
    let radius := ∑ a ∈ S, ∏ i, R i^(a i)
    ∃ B : Matrix δ δ ℂ, B.rank ≤ T.card-S.card ∧ ∀ i j,
      ‖(∑' m, taylorTerm (G j) (z i) m)-B i j‖ ≤
        (H₁+S.card*(radius*H₀*(S.card*(C*H))))*X^(-Z) := by
  intro S T radius
  let E : Matrix δ T ℂ := fun j m => ∏ i, z j i^(m.val i)
  let J : Matrix T δ ℂ := fun m j => (G j).coeff m.val
  let M : Matrix δ δ ℂ := fun i j => ∑' m, taylorTerm (G j) (z i) m
  have Rnn (a : σ →₀ ℕ) : 0 ≤ ∏ i, R i^(a i) := prod_nonneg (fun i _ => pow_nonneg (pos i) _)
  have η : 0 ≤ radius*H₀*X^(-Z) := mul_nonneg (mul_nonneg (sum_nonneg (fun a _ => Rnn a)) hH₀)
    (Real.rpow_nonneg (by linarith) _)
  have residual (i j) : ‖M i j-(E*J) i j‖ ≤ H₁*X^(-Z) :=
    (weightedFreeApproximation w hw Z G R pos H₁ columns X hX z box).2 i j
  have rel (i) (a : S) : ‖(E*(weightedJetMatrix w D Z F).transpose) i a‖ ≤ radius*H₀*X^(-Z) := by
    have eqn : (E*(weightedJetMatrix w D Z F).transpose) i a =
        ∑ m ∈ T, taylorTerm (F*MvPowerSeries.monomial a.val 1) (z i) m := by
      rw [Matrix.mul_apply,← sum_attach T]
      apply sum_congr rfl
      intro m _
      exact mul_comm ..
    rw [eqn]
    apply (weightedRelationRemainder w hw F R pos H₀ summable mass X Z hX (z i) (box i) (root i) a.val).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (single_le_sum (fun a _ => Rnn a) a.property) hH₀)
      (Real.rpow_nonneg (zero_le_one.trans hX) _)
  let relMat : Matrix (↥S) (↥T) ℂ := weightedJetMatrix w D Z F
  obtain ⟨B,rk,est⟩ := jetApproximationOfMinor (α := ↥S) (β := ↥T) (δ := δ) relMat pick ((weightedJetMatrix w D Z F).submatrix id pick)⁻¹ E J M C H
    (H₁*X^(-Z)) (radius*H₀*X^(-Z)) hC η
    inv bounded (fun m j => jets j _ m.property) residual rel
  refine ⟨B,by simpa only [Fintype.card_coe] using rk,?_⟩
  intro i j
  apply (est i j).trans_eq
  simp only [Fintype.card_coe,S]
  ring

end
end SquareFreeQuintic
