/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.LeftLinearWindowBudget
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

open intervalIntegral in
/-- The filtration mean at half slope for bidegree (1,2) on a surface. -/
theorem leftLinearSurfaceFiltrationHalf : filtrationMean (pairedVolume 2 1 2) (1/2) = 1/6 := by
  have integrand : (fun u : ℝ => pairedVolume 2 1 2 (1-2*u) (1/2-u)) =
      fun u => 15/2-30*u^1+30*u^2 := by funext u; norm_num [pairedVolume]; ring
  rw [filtrationMean,min_self,integrand]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [integral_sub,integral_add,integral_const_mul,integral_pow,integral_const]
  norm_num [pairedVolume]

/-- The three left-linear surface rows include a field-degree
divisor in the first row. The budget allows any j ≥ 0. -/
def leftLinearSurfaceRow (s k : ℕ) (t ξ w ρ h : ℝ) : Prop :=
  w = 19/125 ∧ 0.09999 ≤ ρ ∧ h ≤ (1.4851+t*2.0302)/5 ∧
    ((s=1 ∧ k=2 ∧ t=5/6 ∧ ξ=0) ∨ (s=2 ∧ k=1 ∧ t=1/2 ∧ ξ=1-6*w) ∨
      (s=3 ∧ k=1 ∧ t=1/2 ∧ ξ=0))

/-- All three inequalities at the endpoints of the central left window. -/
theorem leftLinearSurfaceBudgets {s k : ℕ} {t ξ w ρ h : ℝ} (row : leftLinearSurfaceRow s k t ξ w ρ h) :
    jointThreshold 2 (pairedVolume 2 1 s 1 t) h ξ (filtrationMean (pairedVolume 2 1 s) t)
      w ((2*(s:ℝ)+1)*w)/(k:ℝ)^(1/(2:ℝ)) < ρ := by
  rcases row with ⟨rfl,hr,hh,hs⟩
  apply lt_of_lt_of_le _ hr
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · apply windowThresholdFromPowers (cap := 23827/37500) (v := 27/10) (q := 147/100) (g := 7/5)
    all_goals norm_num [pairedVolume] at *
    linarith
  · rw [leftLinearSurfaceFiltrationHalf]
    apply windowThresholdFromPowers (cap := 36403/75000) (v := 1369/500) (q := 219/200) (g := 1)
    all_goals norm_num [pairedVolume] at *
    linarith
  · apply windowThresholdFromPowers (cap := 12501/25000) (v := 16/5) (q := 24/25) (g := 1)
    all_goals norm_num [pairedVolume] at *
    linarith

end
end SquareFreeQuintic
