/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.DeterminantMethod

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The short-coordinate weight at layer j=0. Use x=α
in the first block and x=5−2α in the second block. -/
def leftWindowGridWeight (x : ℝ) : ℝ := (x-4*0.15605)/5+0.00001

/-- Expand all five cumulative maxima, indexed from
curves to the ambient fivefold as in the actual tree. -/
theorem fiveStageLayerBudget (m j r₅ r₄ r₃ r₂ r₁ : ℝ) :
    let E₄ := max r₅ r₄
    let E₃ := max E₄ r₃
    let E₂ := max E₃ r₂
    layerBudget m j ![r₁,r₂,r₃,r₄,r₅] = m-5*j+r₅+E₄+E₃+E₂+max E₂ r₁ := by
  let v : Fin 5 → ℝ := ![r₁,r₂,r₃,r₄,r₅]
  have next (i k : Fin 5) (step : i.val+1=k.val) :
      cumulativeExponent v i = max (v i) (cumulativeExponent v k) := by
    have eq : Finset.Ici i = insert i (Finset.Ici k) := by
      ext u
      simp only [Finset.mem_Ici,Finset.mem_insert,Fin.le_def,Fin.ext_iff]
      omega
    unfold cumulativeExponent
    simp only [eq,Finset.sup'_insert (s := Finset.Ici k) ⟨k,Finset.mem_Ici.mpr le_rfl⟩]
  have last : cumulativeExponent v 4 = v 4 := by
    unfold cumulativeExponent
    simp [show Finset.Ici (4:Fin 5) = {4} by decide]
  change m-5*j+∑ i, cumulativeExponent v i = _
  rw [Fin.sum_univ_five,next 0 1 rfl,next 1 2 rfl,next 2 3 rfl,next 3 4 rfl,last]
  simp only [v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four]
  simp [max_comm,max_left_comm]
  ring

end
end SquareFreeQuintic
