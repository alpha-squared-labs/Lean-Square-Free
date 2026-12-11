/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-! Uniform recovery of the five coordinates of a plane from three of them. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix
noncomputable section

private theorem planeMinor {K : Type*} [Field K] (A : Matrix (Fin 5) (Fin 3) K)
    (rank : A.rank = 3) : ∃ s : Fin 3 → Fin 5, (A.submatrix s id).det ≠ 0 := by
  classical
  obtain ⟨ι, select, inj, span, independent⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective select inj
  have card : Fintype.card ι = 3 := by
    rw [← finrank_span_eq_card independent, span, A.finrank_span_range_row, rank]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨select ∘ e, ?_⟩
  have li : LinearIndependent K (A.submatrix (select ∘ e) id).row :=
    independent.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp li)).ne_zero

/-- On every rank-three plane, one coordinate triple recovers all
five coordinates with coefficients of norm at most one. The
reconstruction has sup-norm bound three, uniform in the plane. -/
theorem planeUniformCoordinateChart {K : Type*} [NormedField K] (A : Matrix (Fin 5) (Fin 3) K)
    (rank : A.rank = 3) :
    ∃ s : Fin 3 ↪ Fin 5, ∃ C : Matrix (Fin 5) (Fin 3) K,
      (A.submatrix s id).det ≠ 0 ∧ C.submatrix s id = 1 ∧
      (∀ i j, ‖C i j‖ ≤ 1) ∧
      (∀ x, C *ᵥ (A.mulVec x ∘ s) = A.mulVec x) ∧
      ∀ y, ‖C *ᵥ y‖ ≤ 3 * ‖y‖ := by
  classical
  let block (s : Fin 3 → Fin 5) := A.submatrix s id
  obtain ⟨r, _, largest⟩ := univ.exists_max_image (fun s => ‖(block s).det‖) univ_nonempty
  obtain ⟨seed, good⟩ := planeMinor A rank
  have pos : 0 < ‖(block r).det‖ := (norm_pos_iff.mpr good).trans_le (largest seed (mem_univ _))
  have goodr := norm_pos_iff.mp pos
  have inj : Function.Injective r := by
    intro i j same
    by_contra ne
    exact goodr (Matrix.det_zero_of_row_eq ne (show (block r) i = (block r) j by
      change A (r i) = A (r j); rw [same]))
  let B := block r
  let C := A * B⁻¹
  have recover : C * B = A := B.nonsing_inv_mul_cancel_right A (isUnit_iff_ne_zero.mpr goodr)
  have bounded (i j) : ‖C i j‖ ≤ 1 := by
    have row : ∑ k, (C i k) • B k = A i := by
      funext m
      simpa [Matrix.mul_apply] using congrFun (congrFun recover i) m
    have det := B.det_updateRow_sum j (C i)
    rw [row,smul_eq_mul] at det
    have rep : block (Function.update r j i) = B.updateRow j (A i) := by
      ext m n
      by_cases hj : m=j
      · subst m; simp [block, Matrix.updateRow_self]
      · simp [block,B,Matrix.updateRow_ne hj,Function.update_of_ne hj]
    have le := largest (Function.update r j i) (mem_univ _)
    rw [rep, det, norm_mul] at le
    exact (mul_le_mul_iff_left₀ pos).mp (by simpa [B] using le)
  refine ⟨⟨r,inj⟩,C,goodr,?_,bounded,?_,?_⟩
  · change (A * B⁻¹).submatrix r id = 1
    have ident : (A * B⁻¹).submatrix r id = B * B⁻¹ := rfl
    exact ident.trans (B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr goodr))
  · intro x
    change C *ᵥ (B *ᵥ x) = _
    rw [Matrix.mulVec_mulVec,recover]
  · intro y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      ‖∑ j, C i j * y j‖ ≤ ∑ j, ‖C i j * y j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ‖y‖ := sum_le_sum fun j _ => by
        rw [norm_mul]
        exact (mul_le_mul (bounded i j) (norm_le_pi_norm y j) (norm_nonneg _) zero_le_one).trans (one_mul _).le
      _ = 3 * ‖y‖ := by simp [nsmul_eq_mul]

end
end SquareFreeQuintic
