/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowThresholdPowers
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowLimits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

open intervalIntegral in
/-- Along t=1/2 the boundary filtration follows a single ray to the
origin. Its mean in either paired dimension depends only on r. -/
theorem pairedFiltrationHalf (r l s : ℕ) (dim : r=2 ∨ r=3) (pos : 0 < pairedVolume r l s 1 (1/2)) :
    filtrationMean (pairedVolume r l s) (1/2) = 1/(2*((r:ℝ)+1)) := by
  have ray : (fun u : ℝ => pairedVolume r l s (1-2*u) (1/2-u)) =
      fun u => (1-2*u)^r*pairedVolume r l s 1 (1/2) := by
    funext u; rcases dim with rfl | rfl <;> norm_num [pairedVolume] <;> ring
  rw [filtrationMean,min_self,ray,integral_mul_const,mul_div_cancel_right₀ _ pos.ne']
  rcases dim with rfl | rfl
  · have quad : (fun u : ℝ => (1-2*u)^2) = fun u => 1-4*u^1+4*u^2 := by funext u; ring
    rw [quad]
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_sub,integral_add,integral_const_mul,integral_pow,integral_const]
    norm_num
  · have cube : (fun u : ℝ => (1-2*u)^3) = fun u => 1-6*u^1+12*u^2-8*u^3 := by funext u; ring
    rw [cube]
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_sub,integral_add,integral_const_mul,integral_pow,integral_const]
    norm_num

/-- In the birational row z=5w and D=7w. In the nonbirational
row z=6w and D=8w, with two groups of columns. -/
theorem threefoldQuarticWindowBudgets (k : ℕ) (hk : k=1 ∨ k=2) (h : ℝ) (cost : h ≤ 1/2+1/50000) :
    let w : ℝ := 0.15605
    jointThreshold 3 (pairedVolume 3 4 1 1 (1/2)) h (1-(k+4)*w) (filtrationMean (pairedVolume 3 4 1) (1/2))
      w ((k+6)*w)/(k:ℝ)^(1/(3:ℝ)) < 0.0652 := by
  dsimp only
  rw [pairedFiltrationHalf 3 4 1 (Or.inr rfl) (by norm_num [pairedVolume])]
  rcases hk with rfl | rfl
  · apply windowThresholdFromPowers (cap := 1/2+1/50000-(1-5*0.15605)/8) (v := 31/10) (q := 89/100) (g := 1)
    all_goals norm_num [pairedVolume] at *
    linarith
  · apply windowThresholdFromPowers (cap := 1/2+1/50000-(1-6*0.15605)/8) (v := 31/10) (q := 9/10) (g := 5/4)
    all_goals norm_num [pairedVolume] at *
    linarith

end
end SquareFreeQuintic
