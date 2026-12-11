/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetApproximation

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule
noncomputable section

/-- A block-column approximation in which each row of block j
is multiplied by its own bounded value. The k blocks together
use at most k times the projected approximation rank. -/
theorem pairedRankApproximation {α β : Type*} [Fintype α] [Fintype β] {k : ℕ}
    (M B : Matrix α β ℂ) (d : α → Fin k → ℂ) (C ε : ℝ) (hC : 0 ≤ C)
    (bounded : ∀ i j, ‖d i j‖ ≤ C) (approximation : ∀ i j, ‖M i j-B i j‖ ≤ ε) :
    ∃ N : Matrix α (β × Fin k) ℂ, N.rank ≤ k*B.rank ∧
      ∀ i (p : β × Fin k), ‖d i p.2*M i p.1-N i p‖ ≤ C*ε := by
  classical
  let U := span ℂ (Set.range B.col)
  let f : (Fin k → U) →ₗ[ℂ] (α → ℂ) := {
    toFun := fun s i => ∑ j, d i j*(s j).val i
    map_add' := by intro a b; ext i; simp [mul_add,sum_add_distrib]
    map_smul' := by intro c a; ext i; simp [Finset.mul_sum,mul_left_comm]
  }
  let N : Matrix α (β × Fin k) ℂ := fun i p => d i p.2*B i p.1
  refine ⟨N,?_,?_⟩
  · have inc : span ℂ (Set.range N.col) ≤ f.range := by
      apply span_le.mpr
      rintro _ ⟨p,rfl⟩
      let col : U := ⟨B.col p.1,subset_span ⟨p.1,rfl⟩⟩
      refine ⟨fun j => if j=p.2 then col else 0,?_⟩
      ext i
      change (∑ j, d i j*((if j=p.2 then col else 0 : U) : α → ℂ) i) = d i p.2*B i p.1
      simp [col,ite_apply,apply_ite]
    rw [← N.finrank_span_range_col]
    exact (finrank_mono inc).trans (by simpa [Module.finrank_pi_fintype,U,B.finrank_span_range_col]
      using f.finrank_range_le)
  · intro i p
    change ‖d i p.2*M i p.1-d i p.2*B i p.1‖ ≤ _
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (bounded i p.2) (approximation i p.1) (norm_nonneg _) hC

end
end SquareFreeQuintic
