/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.LeftLinearWindowSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowThresholdPowers

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The seven left-linear rows have time weight one and spatial
bound (2s+1)w. reuses the first four rows at a smaller
prime-product exponent. The s=1 rows are nonbirational. -/
def leftLinearThreefoldRow (s k : ℕ) (t w ρ h : ℝ) : Prop :=
  (t=1/2 ∧ w=0.15605 ∧ 0.0652 ≤ ρ ∧ h≤1/2+1/50000 ∧
    ((s=1 ∧ k=2) ∨ (2 ≤ s ∧ s ≤ 4 ∧ k=1))) ∨
  (t=1 ∧ w=19/125 ∧ ρ=0.063975 ∧ h≤(1.4851+2.0302)/5 ∧
    ((s=1 ∧ k=2) ∨ (2 ≤ s ∧ s ≤ 3 ∧ k=1)))

/-- Actual volume, direction weight, field degree and original height
at both window endpoints. No filtration average is needed when ξ=0. -/
theorem leftLinearThreefoldBudgets {s k : ℕ} {t w ρ h : ℝ} (γ : ℝ) (row : leftLinearThreefoldRow s k t w ρ h) :
    jointThreshold 3 (pairedVolume 3 1 s 1 t) h 0 γ w ((2*(s:ℝ)+1)*w)/(k:ℝ)^(1/(3:ℝ)) < ρ := by
  have check (target cap : ℝ) (height : h ≤ cap) (w₀ : 0 < w) (ρ₀ : 0 ≤ target) (k₀ : 0 < k) :
      (∃ v q g : ℝ, 0 < v ∧ 0 ≤ q ∧ 0 ≤ g ∧ v^3 ≤ pairedVolume 3 1 s 1 t ∧
        q^3*((2*(s:ℝ)+1)*w) ≤ 1 ∧ g^3 ≤ k ∧ (4/3:ℝ)*cap < (target*g+w*q)*v) →
      jointThreshold 3 (pairedVolume 3 1 s 1 t) h 0 γ w ((2*(s:ℝ)+1)*w)/(k:ℝ)^(1/(3:ℝ)) < target := by
    rintro ⟨v,q,g,vp,qp,gp,vol,save,rank,strict⟩
    apply windowThresholdFromPowers (cap := cap) (v := v) (q := q) (g := g)
    · decide
    · exact (pow_pos vp _).trans_le vol
    · positivity
    · exact_mod_cast k₀
    · norm_num
    · exact w₀.le
    · exact ρ₀
    · exact vp.le
    · exact qp
    · exact gp
    · exact vol
    · simpa using save
    · exact rank
    · simpa using height
    · norm_num; linarith
  rcases row with ⟨rfl,rfl,rho,hh,hs⟩ | ⟨rfl,rfl,rfl,hh,hs⟩
  · apply lt_of_lt_of_le _ rho
    rcases hs with ⟨rfl,rfl⟩ | ⟨lo,hi,rfl⟩
    · apply check _ _ hh (by norm_num) (by norm_num) (by decide)
      exact ⟨49/20,5/4,5/4,by norm_num [pairedVolume]⟩
    · apply check _ _ hh (by norm_num) (by norm_num) (by decide)
      interval_cases s
      · exact ⟨73/25,27/25,1,by norm_num [pairedVolume]⟩
      · exact ⟨16/5,19/20,1,by norm_num [pairedVolume]⟩
      · exact ⟨7/2,17/20,1,by norm_num [pairedVolume]⟩
  · rcases hs with ⟨rfl,rfl⟩ | ⟨lo,hi,rfl⟩
    · apply check _ _ hh (by norm_num) (by norm_num) (by decide)
      exact ⟨7/2,5/4,5/4,by norm_num [pairedVolume]⟩
    · apply check _ _ hh (by norm_num) (by norm_num) (by decide)
      interval_cases s
      · exact ⟨41/10,109/100,1,by norm_num [pairedVolume]⟩
      · exact ⟨9/2,97/100,1,by norm_num [pairedVolume]⟩

end
end SquareFreeQuintic
