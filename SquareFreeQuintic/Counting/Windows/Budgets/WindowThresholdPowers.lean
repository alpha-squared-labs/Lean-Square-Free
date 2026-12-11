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

/-- Rational lower bounds on three positive radicals certify the strict determinant
threshold, with the filtration contribution included in the height bound. -/
theorem windowThresholdFromPowers (r : ℕ) (V h ξ γ w D k ρ cap v q g : ℝ)
    (rp : 0 < r) (vp : 0 < V) (dp : 0 < D) (kp : 0 < k) (ξ₁ : ξ ≤ 1) (wp : 0 ≤ w) (ρp : 0 ≤ ρ)
    (v₀ : 0 ≤ v) (q₀ : 0 ≤ q) (g₀ : 0 ≤ g)
    (volume : v^r ≤ V) (saving : q^r*D ≤ 1-ξ) (field : g^r ≤ k)
    (height : h-ξ*γ ≤ cap) (margin : (1+1/(r:ℝ))*cap < (ρ*g+w*q)*v) :
    jointThreshold r V h ξ γ w D/k^(1/(r:ℝ)) < ρ := by
  have pos : (0:ℝ) < r := by exact_mod_cast rp
  have root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (pow : x^r ≤ y) : x ≤ y^(1/(r:ℝ)) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos hx hy pos,Real.rpow_natCast]; exact pow
  have vol := root v V v₀ vp.le volume
  have realRoot := root q ((1-ξ)/D) q₀ (div_nonneg (sub_nonneg.mpr ξ₁) dp.le) ((le_div_iff₀ dp).mpr saving)
  have rank := root g k g₀ kp.le field
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos kp _),jointThreshold,sub_lt_iff_lt_add,div_lt_iff₀ (Real.rpow_pos_of_pos vp _)]
  calc
    _ ≤ (1+1/(r:ℝ))*cap := mul_le_mul_of_nonneg_left height (by positivity)
    _ < (ρ*g+w*q)*v := margin
    _ ≤ _ := by gcongr

end
end SquareFreeQuintic
