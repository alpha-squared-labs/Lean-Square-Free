/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowLayerBudget
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleEndpointBounds
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleModelComparison

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The cumulative budget on a whole row interval is bounded by the larger
endpoint cap. Both choices remain available at a shared endpoint. -/
theorem middleWindowRowBudget (i : Fin 9) (α : ℝ) (lo : (middleWindowRows i).lo ≤ α)
    (hi : α ≤ (middleWindowRows i).hi) :
    let r := middleWindowRows i
    middleEndpointBound r.upper r.tFive r.ξFive r.tSurface α (max (r.leftUnits/10^8) (r.rightUnits/10^8)) := by
  let r := middleWindowRows i
  obtain ⟨⟨le₃,leSum,leM⟩,⟨ri₃,riSum,riM⟩⟩ := middleWindowEndpointBounds i
  obtain ⟨stage,total⟩ := middleWindowEndpointComparison r.upper r.tFive r.ξFive r.tSurface r.lo r.hi α lo hi
  refine ⟨stage.trans_lt (max_lt le₃ ri₃),total.trans_lt (max_lt (leSum.trans_le (le_max_left ..))
    (riSum.trans_le (le_max_right ..))),?_⟩
  obtain ⟨a,b,c,d,e⟩ := leM
  obtain ⟨a',b',c',d',e'⟩ := riM
  exact ⟨middleModelMarginBetween _ _ _ _ _ _ _ _ lo hi a a',middleModelMarginBetween _ _ _ _ _ _ _ _ lo hi b b',
    middleModelMarginBetween _ _ _ _ _ _ _ _ lo hi c c',middleModelMarginBetween _ _ _ _ _ _ _ _ lo hi d d',
    middleModelMarginBetween _ _ _ _ _ _ _ _ lo hi e e'⟩

local macro "use_row" i:num : tactic => `(tactic| (refine ⟨$i,?_⟩; norm_num [middleWindowRows] <;> constructor <;> linarith))

private theorem coversMiddle (α : ℝ) (left : 1.2501 ≤ α) (right : α ≤ 1.485) :
    ∃ i : Fin 9, (middleWindowRows i).lo ≤ α ∧ α ≤ (middleWindowRows i).hi := by
  by_cases a : α ≤ 1.30
  · use_row 0
  by_cases b : α ≤ 1.33
  · use_row 1
  by_cases c : α ≤ 4/3
  · use_row 2
  by_cases d : α ≤ 1.35
  · use_row 3
  by_cases e : α ≤ 1.37
  · use_row 4
  by_cases f : α ≤ 1.385
  · use_row 5
  by_cases g : α ≤ 1.41
  · use_row 6
  by_cases h : α ≤ 1.45
  · use_row 7
  use_row 8

/-- Uniform real-parameter form. Returns a row containing α, E₃ < 0.06841174,
budget < 0.99987897, and KB₀−3C > 0.4857 for all five models. -/
theorem middleWindowUniformBudget (α : ℝ) (left : 1.2501 ≤ α) (right : α ≤ 1.485) :
    ∃ i : Fin 9, let r := middleWindowRows i
      r.lo ≤ α ∧ α ≤ r.hi ∧ middleEndpointBound r.upper r.tFive r.ξFive r.tSurface α 0.99987897 := by
  obtain ⟨i,lo,hi⟩ := coversMiddle α left right
  obtain ⟨stage,sum,models⟩ := middleWindowRowBudget i α lo hi
  have cap : let r := middleWindowRows i
      max ((r.leftUnits:ℝ)/10^8) ((r.rightUnits:ℝ)/10^8) ≤ 0.99987897 := by
    fin_cases i <;> norm_num [middleWindowRows]
  exact ⟨i,lo,hi,stage,sum.trans_le cap,models⟩

/-- The actual five thresholds, ordered as in countTreeBudget. Only
the surface and curve stages pay the additional grid layer j. -/
def middleWindowLayerExponents (r : MiddleWindowRow) (α j : ℝ) : Fin 5 → ℝ :=
  let surface := middleSurfaceExponent r.tSurface α+j
  ![surface,surface,middleThreefoldExponent r.upper α,0.061,middleFiveExponent r.tFive r.ξFive α]

/-- Apply the row chosen solely from α to every nonnegative grid layer.
The exponent is that with the maxima taken by the counting tree. -/
theorem middleWindowLayerBudget (α : ℝ) (left : 1.2501 ≤ α) (right : α ≤ 1.485) :
    ∃ i : Fin 9, let r := middleWindowRows i
      r.lo ≤ α ∧ α ≤ r.hi ∧ ∀ j : ℝ, 0 ≤ j →
        layerBudget (4*0.15605) j (middleWindowLayerExponents r α j) < 0.99987897-3*j := by
  obtain ⟨i,lo,hi,stage,budget,_⟩ := middleWindowUniformBudget α left right
  refine ⟨i,lo,hi,?_⟩
  intro j hj
  let r := middleWindowRows i
  have floor : 0.0837 ≤ middleSurfaceExponent r.tSurface α := (le_max_left ..).trans (le_max_left ..)
  have dominates : middleCumulativeThree r.upper r.tFive r.ξFive α ≤ middleSurfaceExponent r.tSurface α+j := by
    linarith
  rw [middleWindowLayerExponents,fiveStageLayerBudget]
  change _ + max (middleCumulativeThree r.upper r.tFive r.ξFive α) (middleSurfaceExponent r.tSurface α+j) +
    max (max (middleCumulativeThree r.upper r.tFive r.ξFive α) (middleSurfaceExponent r.tSurface α+j)) (middleSurfaceExponent r.tSurface α+j) < _
  simp only [max_eq_right dominates,max_self]
  unfold middleCumulativeBudget at budget
  change 4*0.15605+middleFiveExponent r.tFive r.ξFive α+max (middleFiveExponent r.tFive r.ξFive α) 0.061+
    middleCumulativeThree r.upper r.tFive r.ξFive α+2*middleSurfaceExponent r.tSurface α < 0.99987897 at budget
  change 4*0.15605-5*j+middleFiveExponent r.tFive r.ξFive α+max (middleFiveExponent r.tFive r.ξFive α) 0.061+
    middleCumulativeThree r.upper r.tFive r.ξFive α+(middleSurfaceExponent r.tSurface α+j)+
    (middleSurfaceExponent r.tSurface α+j) < _
  linarith

end
end SquareFreeQuintic
