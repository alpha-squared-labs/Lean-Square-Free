/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Curves.CurveShortClassCount
public import SquareFreeQuintic.Determinant.ShortLattice.CurveWeightedBudget

/-! Both good-prime thresholds on a short lattice cell. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
noncomputable section

/-- A single column count works for both tests, before the box,
scale, mixed degree and prime product are chosen. The height
constants are absorbed in the arbitrarily small positive slack. -/
theorem curveShortClassThreshold (M : ℕ) (K δ : ℝ) (hK : 0≤K) (pos : 0<δ) :
    ∃ n : ℕ,0 < n ∧ ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,0 < b → b≤M → ∀ U V : ℝ,
      0≤U → U≤1 → 0≤V → ∀ q : ℕ,X^(min U (V/b)+δ)≤(q:ℝ) →
      curveShortClassCut 1 n q (K*X^U) (K*X^U) ∨ curveShortClassCut b n q (K*X^U) (K*X^V) := by
  have half : 0<δ/2 := by linarith
  obtain ⟨n,pn,all⟩ := curveWeightedThreshold M (δ/2) half
  refine ⟨n,pn,?_⟩
  filter_upwards [all,eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,
    (tendsto_rpow_atTop half).eventually_ge_atTop K] with X all one large grow b hb cap U V hu upper hv q product
  have xp : 0<X := zero_lt_one.trans_le one
  have up : K*X^U≤X^2 := by
    rw [pow_two]
    exact mul_le_mul large ((Real.rpow_le_rpow_of_exponent_le one upper).trans_eq (Real.rpow_one X)) (Real.rpow_nonneg xp.le _) xp.le
  have cut (d : ℕ) (pd : 0 < d) (bound : d≤M) (w : ℝ) (hw : 0≤w) (eqn : w/d=min U (V/b)) :
      curveShortClassCut d n q (K*X^U) (K*X^w) := by
    have hd : 1≤(d:ℝ) := by exact_mod_cast pd
    let R := X^(w/d+δ/2)
    have size : K*X^w≤R^d := by
      calc
        _ ≤ X^(δ/2)*X^w := mul_le_mul_of_nonneg_right grow (Real.rpow_nonneg xp.le _)
        _ = X^(δ/2+w) := (Real.rpow_add xp ..).symm
        _ ≤ X^((w/d+δ/2)*d) := by
          apply Real.rpow_le_rpow_of_exponent_le one
          rw [add_mul,div_mul_cancel₀ w (by positivity : (d:ℝ)≠0)]
          linarith [le_mul_of_one_le_right half.le hd]
        _ = R^d := Real.rpow_mul_natCast xp.le _ _
    have small := all d pd bound _ _ R (mul_nonneg hK (Real.rpow_nonneg xp.le _)) up
      (mul_nonneg hK (Real.rpow_nonneg xp.le _)) size (Real.one_le_rpow one (add_nonneg (div_nonneg hw (Nat.cast_nonneg _)) half.le))
    have base : R*X^(δ/2)≤(q:ℝ) := by
      change X^(w/d+δ/2)*X^(δ/2)≤_
      rw [←Real.rpow_add xp,eqn,show min U (V/b)+δ/2+δ/2=min U (V/b)+δ by ring]
      exact product
    exact small.trans_le (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg xp.le _) (Real.rpow_nonneg xp.le _)) base _)
  rcases le_total U (V/b) with l|r
  · exact Or.inl (cut 1 (by decide) (by omega) U hu (by simp [min_eq_left l]))
  · exact Or.inr (cut b hb cap V hv (min_eq_right r).symm)

end
end SquareFreeQuintic
