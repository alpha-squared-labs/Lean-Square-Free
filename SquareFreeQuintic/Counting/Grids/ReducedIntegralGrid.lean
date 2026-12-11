/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.GridReduction
public import SquareFreeQuintic.Counting.Grids.IntegralGrid
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace SquareFreeQuintic
open Module
open scoped NumberField
noncomputable section

/-- Index of the half-open layer. In particular an exact power at an upper
endpoint belongs to the next layer. -/
def gridLayerIndex (M : ℕ) (X m τ : ℝ) (c d : Fin 4 → ℤ) : ℕ :=
  ⌊Real.logb X (gridLayerRatio M X m c d) / τ⌋₊

/-- The layer indices range over a fixed finite interval. -/
theorem gridLayerIndex_spec (M : ℕ) {X m τ : ℝ} (hX : 1 < X) (hm : 0 ≤ m) (hτ : 0 < τ)
    (c d : Fin 4 → ℤ) :
    let k := gridLayerIndex M X m τ c d
    let j := (k : ℝ)*τ
    k ≤ ⌊(m/5)/τ⌋₊ ∧ X^j ≤ gridLayerRatio M X m c d ∧ gridLayerRatio M X m c d < X^(j+τ) := by
  intro k j
  let J := gridLayerRatio M X m c d
  have one : 1 ≤ J := le_max_left .. 
  have pos := zero_lt_one.trans_le one
  have low : (k : ℝ) ≤ Real.logb X J / τ := Nat.floor_le (div_nonneg (Real.logb_nonneg hX one) hτ.le)
  have lo : X^j ≤ J := (Real.le_logb_iff_rpow_le hX pos).mp ((le_div_iff₀ hτ).mp low)
  have high : Real.logb X J / τ < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hi := (div_lt_iff₀ hτ).mp high
  refine ⟨Nat.le_floor ((le_div_iff₀ hτ).mpr (gridLayerExponent_le hX hm c d lo)),lo,?_⟩
  apply (Real.logb_lt_iff_lt_rpow hX pos).mp
  simpa [j,add_mul] using hi

/-- Both bounds for actual algebraic integers. The bases are fixed by mesh
and cell before the two elements and scales are specified. The layer
is computed from the two actual cells and its upper edge is automatic. -/
theorem reducedIntegralPairedHeights {K : Type} [Field K] [NumberField K]
    (T : OAI.QuarticPowerFree.IntegralEmbeddingChart K 5) (H : ℝ) (hH : 0 < H) :
    ∃ basis : ℕ → (Fin 4 → ℤ) → Basis (Fin 5) ℤ (Fin 5 → ℤ), ∃ D : ℝ, 0 < D ∧
      ∀ (M : ℕ) (X m τ a t : ℝ) (n : ℕ) (α β : 𝓞 K), 0 < M → 1 < X → 0 ≤ m → 0 < τ →
      α ≠ 0 → β ≠ 0 → (∀ i, ‖T.σ i (α : K)‖ ≤ H*X^(a/5)) →
      (∀ i, ‖T.σ i (β : K)‖ ≤ H*X^(t/5)) →
      let cells := (integralGridLabel T M (n,α,β)).2
      let k := gridLayerIndex M X m τ cells.1 cells.2
      let j := (k : ℝ)*τ
      k ≤ ⌊(m/5)/τ⌋₊ ∧ X^j ≤ gridLayerRatio M X m cells.1 cells.2 ∧
      ∀ i, |((basis M cells.1).repr (integralGridVector T α) i : ℝ)| ≤ D*X^((a-m)/5+j+τ) ∧
        |((basis M cells.2).repr (integralGridVector T β) i : ℝ)| ≤ D*X^((t-m)/5+j+τ) := by
  choose basis product using existsReducedGridBasis
  obtain ⟨D,hD,bound⟩ := integralPairedCoordinateHeights T 1024 H (by norm_num) hH
  refine ⟨basis,D,hD,?_⟩
  intro M X m τ a t n α β hM hX hm hτ hα hβ hA hB cells k j
  obtain ⟨index,low,high⟩ := gridLayerIndex_spec M hX hm hτ cells.1 cells.2
  exact ⟨index,low,bound M X m j τ a t n α β _ _ hM (zero_lt_one.trans hX) hα hβ hA hB
    (product M cells.1) (product M cells.2) high.le⟩

end
end SquareFreeQuintic
