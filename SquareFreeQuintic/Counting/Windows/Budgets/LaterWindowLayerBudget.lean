/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowLayerBudget

/-! The cumulative numerical budgets. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The five local targets, indexed from curves to fivefolds. -/
def centralLeftLayerExponents (j : ℝ) : Fin 5 → ℝ :=
  ![0.091+j/2,0.09999+j/2,0.063975+j/2,0.063975,0.063975]

/-- The five local targets at displacement `δ = η-3/2`. -/
def centralRightLayerExponents (δ j : ℝ) : Fin 5 → ℝ :=
  ![0.092+j/2,max 0.10045 (0.09002+0.100*δ)+j/2,0.06866+j/2,0.06516,0.06516-0.081*δ]

/-- The five local targets at displacement `δ = η-5/3`. -/
def rightEndpointLayerExponents (δ j : ℝ) : Fin 5 → ℝ :=
  ![0.118+j/2,max 0.126 (0.11678+δ/10)+j/2,0.092+j/2,0.077-0.100*δ,0.077-0.100*δ]

/-- The exact cumulative sum on the left of 3/2. -/
theorem centralLeftLayerBudget (j : ℝ) (hj : 0 ≤ j) :
    layerBudget (4*0.152) j (centralLeftLayerExponents j) = 0.999905-7*j/2 := by
  rw [centralLeftLayerExponents,fiveStageLayerBudget]
  have third : (0.063975:ℝ) ≤ 0.063975+j/2 := by linarith
  have second : (0.063975:ℝ)+j/2 ≤ 0.09999+j/2 := by linarith
  have first : (0.091:ℝ)+j/2 ≤ 0.09999+j/2 := by linarith
  rw [max_self,max_eq_right third,max_eq_right second,max_eq_left first]
  ring

/-- The exact cumulative sum on the right of 3/2. -/
theorem centralRightLayerBudget (δ j : ℝ) (hd : 0 ≤ δ) (hj : 0 ≤ j) :
    layerBudget (4*0.15) j (centralRightLayerExponents δ j) = centralBudget δ-7*j/2 := by
  rw [centralRightLayerExponents,fiveStageLayerBudget]
  have fourth : (0.06516:ℝ)-0.081*δ ≤ 0.06516 := by linarith
  have third : (0.06516:ℝ) ≤ 0.06866+j/2 := by linarith
  have second : (0.06866:ℝ)+j/2 ≤ max 0.10045 (0.09002+0.100*δ)+j/2 :=
    add_le_add ((by norm_num : (0.06866:ℝ) ≤ 0.10045).trans (le_max_left ..)) le_rfl
  have first : (0.092:ℝ)+j/2 ≤ max 0.10045 (0.09002+0.100*δ)+j/2 :=
    add_le_add ((by norm_num : (0.092:ℝ) ≤ 0.10045).trans (le_max_left ..)) le_rfl
  rw [max_eq_right fourth,max_eq_right third,max_eq_right second,max_eq_left first]
  unfold centralBudget
  ring

/-- The exact maximum of the two affine budgets. -/
theorem rightEndpointLayerBudget (δ j : ℝ) (hd : 0 ≤ δ) (hj : 0 ≤ j) :
    layerBudget (4*0.125) j (rightEndpointLayerExponents δ j) = max (0.998-0.2*δ) 0.97956-7*j/2 := by
  rw [rightEndpointLayerExponents,fiveStageLayerBudget]
  have third : (0.077:ℝ)-0.100*δ ≤ 0.092+j/2 := by linarith
  have second : (0.092:ℝ)+j/2 ≤ max 0.126 (0.11678+δ/10)+j/2 :=
    add_le_add ((by norm_num : (0.092:ℝ) ≤ 0.126).trans (le_max_left ..)) le_rfl
  have first : (0.118:ℝ)+j/2 ≤ max 0.126 (0.11678+δ/10)+j/2 :=
    add_le_add ((by norm_num : (0.118:ℝ) ≤ 0.126).trans (le_max_left ..)) le_rfl
  rw [max_self,max_eq_right third,max_eq_right second,max_eq_left first]
  by_cases h : (0.11678:ℝ)+δ/10 ≤ 0.126
  · rw [max_eq_left h,max_eq_left (show (0.97956:ℝ) ≤ 0.998-0.2*δ by linarith)]
    ring
  · have k := le_of_not_ge h
    rw [max_eq_right k,max_eq_right (show (0.998:ℝ)-0.2*δ ≤ 0.97956 by linarith)]
    ring

/-- The two published central budgets and the stronger right-hand
subinterval, with the losses used in the actual single-segment estimates. -/
theorem centralLayerExponentBounds (δ j : ℝ) (hd : 0 ≤ δ) (top : δ ≤ 5/3-3/2) (hj : 0 ≤ j) :
    layerBudget (4*0.152) j (centralLeftLayerExponents j)+0.000025 ≤ 0.99993 ∧
      layerBudget (4*0.15) j (centralRightLayerExponents δ j)+0.00002 ≤ 0.99990 ∧
      (127/80-3/2 ≤ δ → layerBudget (4*0.15) j (centralRightLayerExponents δ j)+0.00002 ≤ 0.99888) := by
  rw [centralLeftLayerBudget j hj,centralRightLayerBudget δ j hd hj]
  have total := centralBudgetEndpoints.2.2.1 δ hd top
  rw [centralBudgetEndpoints.1] at total
  refine ⟨by linarith,by linarith,fun lo => ?_⟩
  have bound := restrictedBudgets.1 δ lo top
  change centralBudget δ+0.00002 ≤ 0.99888 at bound
  linarith

/-- The full and restricted exponents. -/
theorem rightEndpointLayerExponentBounds (δ j : ℝ) (hd : 0 ≤ δ) (top : δ ≤ 13/30) (hj : 0 ≤ j) :
    layerBudget (4*0.125) j (rightEndpointLayerExponents δ j)+0.0005 ≤ 0.9985 ∧
      (1.76-5/3 ≤ δ → layerBudget (4*0.125) j (rightEndpointLayerExponents δ j)+0.00020 ≤ 0.97976) := by
  rw [rightEndpointLayerBudget δ j hd hj]
  have total : max (0.998-0.2*δ) 0.97956 ≤ 0.998 := max_le (by linarith) (by norm_num)
  refine ⟨by linarith,fun lo => ?_⟩
  rw [restrictedBudgets.2 δ lo (by linarith)]
  linarith

end
end SquareFreeQuintic
