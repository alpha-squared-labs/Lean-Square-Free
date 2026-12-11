/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLayers
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.RightLinearInterpolation

/-! The large-bidegree contact bounds. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The contact bound in units of the direction
weight is 2l if s = 1 and 2l+3s−1 otherwise. -/
def threefoldLargeContactDegree (l s : ℕ) : ℕ :=
  if s=1 then 2*l else 2*(l+s)+s-1

/-- Spatial interpolation orders of the actual residual time layers. -/
def threefoldLargeLayerDegree (l s : ℕ) (k : WindowTimeOrder l s) : ℕ :=
  let a := l-2*k.val
  let b := s-k.val
  if b=0 then a else if s=1 then 2*l else 2*(a+b)+(min a b-1)

/-- The zero and positive time layers use the same
residual bidegrees as the cleared equation. -/
theorem threefoldLargeLayerInterpolation (l s : ℕ) (rightLinear : s=1 → 7 ≤ l)
    (k : WindowTimeOrder l s) :
    Interpolates 3 (l-2*k.val) (s-k.val) (threefoldLargeLayerDegree l s k) := by
  by_cases pure : s-k.val=0
  · simpa [threefoldLargeLayerDegree,pure] using (pureBoundaryUpper 3 (l-2*k.val) 0).1
  by_cases one : s=1
  · have high := rightLinear one
    have zero : k.val=0 := by omega
    have degree : rightLinearSliceDegree l=2*l := by unfold rightLinearSliceDegree; split_ifs <;> omega
    simpa [threefoldLargeLayerDegree,one,zero,degree] using rightLinearSliceInterpolation 3 l
  · simpa [threefoldLargeLayerDegree,pure,one] using (twoToFourInterpolation (l-2*k.val) (s-k.val)).2.1

/-- For `z = 1` all layers of the large threefold rows have weight at
most the advertised contact, including a last layer of pure left degree. -/
theorem threefoldLargeLayerWeight (l s : ℕ) (high : (s=1 ∧ 7 ≤ l) ∨ (2 ≤ s ∧ 6 ≤ l+s))
    (k : WindowTimeOrder l s) :
    (k.val:ℝ)+(threefoldLargeLayerDegree l s k:ℝ)*0.15605 ≤ (threefoldLargeContactDegree l s:ℝ)*0.15605 := by
  have hk : k.val < min (l/2) s+1 := k.isLt
  have kl : 2*k.val ≤ l := by omega
  have ks : k.val ≤ s := by omega
  rcases high with ⟨rfl,hl⟩ | ⟨hs,total⟩
  · by_cases zero : k.val=0
    · simp [threefoldLargeLayerDegree,threefoldLargeContactDegree,zero]
    have one : k.val=1 := by omega
    have gap : threefoldLargeLayerDegree l 1 k+9 ≤ threefoldLargeContactDegree l 1 := by
      simp [threefoldLargeLayerDegree,threefoldLargeContactDegree,one]
      omega
    have gapCast : (threefoldLargeLayerDegree l 1 k:ℝ)+9 ≤ (threefoldLargeContactDegree l 1:ℝ) := by
      exact_mod_cast gap
    rw [one]
    linarith only [gapCast]
  have notOne : s ≠ 1 := by omega
  by_cases pure : s-k.val=0
  · have gap : threefoldLargeLayerDegree l s k+7*k.val ≤ threefoldLargeContactDegree l s+1 := by
      simp [threefoldLargeLayerDegree,threefoldLargeContactDegree,pure,notOne]
      omega
    have gapCast : (threefoldLargeLayerDegree l s k:ℝ)+7*(k.val:ℝ) ≤ (threefoldLargeContactDegree l s:ℝ)+1 := by
      exact_mod_cast gap
    have two : (2:ℝ) ≤ k.val := by exact_mod_cast (show 2 ≤ k.val by omega)
    linarith only [gapCast,two]
  have gap : threefoldLargeLayerDegree l s k+7*k.val ≤ threefoldLargeContactDegree l s := by
    simp [threefoldLargeLayerDegree,threefoldLargeContactDegree,pure,notOne]
    omega
  have gapCast : (threefoldLargeLayerDegree l s k:ℝ)+7*(k.val:ℝ) ≤ (threefoldLargeContactDegree l s:ℝ) := by
    exact_mod_cast gap
  linarith only [gapCast, Nat.cast_nonneg (α := ℝ) k.val]

end
end SquareFreeQuintic
