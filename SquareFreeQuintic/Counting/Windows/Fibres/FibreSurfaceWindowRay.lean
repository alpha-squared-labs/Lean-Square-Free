/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCentreMovingWindow
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow

/-! The finite choice of a positive ray for the two moving surface bases. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- Choose the section ray and the numerical prime budget before
choosing a degree. The height is an upper bound throughout the
indicated window row. A zero centre multiplicity is allowed. -/
theorem fibreSurfaceWindowRay (row : LowMiddleWindowRow) (right : Bool) (d : ℕ → ℕ) (e M mo : ℕ)
    (primeSide : right = false → 0 < mo → fibreCentreWindowAt d e M mo)
    (cofactorSide : right = true → 0 < mo →
      (2/3:ℝ)/(mixedVolume 3 d 1 (1/2))^(1/3:ℝ)-(0.15605^2/mo)^(1/3:ℝ)<0.0652) :
    ∃ (a b : ℕ) (h ρ : ℝ), 0 < a ∧ 0 < b ∧
      (mo = 0 ∨ (1+1/(3:ℝ))*h/(mixedVolume 3 d 1 ((b:ℝ)/a))^(1/3:ℝ)-
        (0.15605^2/mo)^(1/3:ℝ) < ρ) ∧
      ∀ η j : ℝ, windowParentRowContains row η →
        (η+((b:ℝ)/a)*(5-2*η))/5 ≤ h ∧ ρ ≤ windowParentRowExponents row η j 2 := by
  let result (a b : ℕ) (h ρ : ℝ) :=
    0 < a ∧ 0 < b ∧
    (mo = 0 ∨ (1+1/(3:ℝ))*h/(mixedVolume 3 d 1 ((b:ℝ)/a))^(1/3:ℝ)-
      (0.15605^2/mo)^(1/3:ℝ) < ρ) ∧
    ∀ η j : ℝ, windowParentRowContains row η →
      (η+((b:ℝ)/a)*(5-2*η))/5 ≤ h ∧ ρ ≤ windowParentRowExponents row η j 2
  have ordinary (η j : ℝ) : (0.0652:ℝ) ≤ windowParentRowExponents row η j 2 := by
    refine le_trans ?_ (windowParentThreefoldLowerBound row η j)
    cases row with
    | low => norm_num
    | middle k =>
      change (0.0652:ℝ) ≤ (if (middleWindowRows k).upper then 0.0652 else 0.06725)
      cases (middleWindowRows k).upper <;> norm_num
  have half (ρ : ℝ)
      (budget : ∀ η j : ℝ, ρ ≤ windowParentRowExponents row η j 2)
      (threshold : 0 < mo →
        (2/3:ℝ)/(mixedVolume 3 d 1 (1/2))^(1/3:ℝ)-(0.15605^2/mo)^(1/3:ℝ)<ρ) :
      result 2 1 (1/2) ρ := by
    refine ⟨by decide,by decide,or_iff_not_imp_left.mpr (fun m => ?_),fun η j _ => ⟨?_,budget η j⟩⟩
    · have h := threshold (Nat.pos_of_ne_zero m)
      norm_num at h ⊢
      exact h
    · norm_num
      linarith
  by_cases side : right = true
  · exact ⟨2,1,1/2,0.0652,half 0.0652 ordinary (cofactorSide side)⟩
  have left := primeSide (Bool.eq_false_iff.mpr side)
  by_cases ex : e=6 ∧ M=10
  · have exceptional : 0 < mo →
        (2/3:ℝ)/(mixedVolume 3 d 1 (1/2))^(1/3:ℝ)-(0.15605^2/mo)^(1/3:ℝ)<0.06725 := by
      intro mp
      have cut := (left mp 1).1
      simp only [ex] at cut
      norm_num at cut ⊢
      exact cut
    cases row with
    | low =>
      exact ⟨2,1,1/2,0.06725,half 0.06725
        (fun η j => (by norm_num : (0.06725:ℝ) ≤ 0.06825).trans (windowParentThreefoldLowerBound .low η j)) exceptional⟩
    | middle k =>
      by_cases upper : (middleWindowRows k).upper = true
      · refine ⟨5,3,1367/2500,0.0652,by decide,by decide,or_iff_not_imp_left.mpr (fun m => ?_),?_⟩
        · have cut := (left (Nat.pos_of_ne_zero m) 1.33).2 ex.1 ex.2 le_rfl
          norm_num at cut ⊢
          exact cut
        · intro η j contains
          have range : η ∈ Set.Icc (1.33:ℝ) 1.485 := by
            simpa [upper] using middleWindowRowSide k contains
          exact ⟨by norm_num; linarith [range.1],ordinary η j⟩
      · exact ⟨2,1,1/2,0.06725,half 0.06725
          (fun η j => by simpa [Bool.eq_false_iff.mpr upper] using
            windowParentThreefoldLowerBound (.middle k) η j) exceptional⟩
  · refine ⟨2,1,1/2,0.0652,half 0.0652 ordinary (fun mp => ?_)⟩
    have cut := (left mp 1).1
    simp only [ex,ite_false] at cut
    norm_num at cut ⊢
    exact cut

end
end SquareFreeQuintic
