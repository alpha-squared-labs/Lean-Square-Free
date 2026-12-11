/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The nine componentwise alternatives remaining after the direct
cuts have been removed. Five of these use the (3,7,5) model. -/
def middleSurfaceAlternatives (e h d : ℕ) : Prop :=
  let fits := fun a b c => a ≤ e ∧ b ≤ h ∧ c ≤ d
  fits 3 7 5 ∨ fits 3 8 4 ∨ fits 4 9 2 ∨ fits 4 6 4 ∨ fits 5 5 4 ∨
    fits 4 5 5 ∨ fits 2 10 4 ∨ fits 2 9 12 ∨ fits 2 8 20

private theorem componentBounds {a b c e h d : ℕ} (t : ℝ) (ht : 0 ≤ t) (half : t ≤ 1/2)
    (order : a ≤ e ∧ b ≤ h ∧ c ≤ d) :
    mixedVolume 2 (middleModelDegree a b c) 1 t ≤ mixedVolume 2 (middleModelDegree e h d) 1 t ∧
      middleFiltrationNumerator a b t ≤ middleFiltrationNumerator e h t := by
  obtain ⟨ha,hb,hc⟩ := order
  have A : (a:ℝ) ≤ e := by exact_mod_cast ha
  have B : (b:ℝ) ≤ h := by exact_mod_cast hb
  have C : (c:ℝ) ≤ d := by exact_mod_cast hc
  have n₁ : 0 ≤ 1-t := by linarith
  have n₂ : 0 ≤ 1-2*t := by linarith
  constructor
  · simp only [middleModelVolume,one_pow,mul_one]; gcongr
  · unfold middleFiltrationNumerator; gcongr

/-- The ray is chosen from the intersection
data before the grid layer j. All determinant
comparisons use the actual mixed volume. -/
theorem middleWindowSurfaceChoice (i : Fin 9) (α : ℝ) (lo : (middleWindowRows i).lo ≤ α)
    (hi : α ≤ (middleWindowRows i).hi) (e h d : ℕ) (types : middleSurfaceAlternatives e h d) :
    let r := middleWindowRows i
    ∃ t : ℝ, (t=r.tSurface ∨ t=1/4 ∨ t=1/3) ∧ ∀ j : ℝ, 0 ≤ j →
      shortLatticeThreshold 2 (middleModelDegree e h d)
        (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t+0.000001 ≤
      middleSurfaceExponent r.tSurface α+j := by
  let r := middleWindowRows i
  obtain ⟨_,_,ma,mb,mc,md,me⟩ := middleWindowRowBudget i α lo hi
  let ray := fun t : ℝ => t=r.tSurface ∨ t=1/4 ∨ t=1/3
  let cap := middleSurfaceExponent r.tSurface α
  let fits := fun a b c => a ≤ e ∧ b ≤ h ∧ c ≤ d
  let cost := fun j t => shortLatticeThreshold 2 (middleModelDegree e h d)
    (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t
  change ∃ t, ray t ∧ ∀ j : ℝ, 0 ≤ j → cost j t+0.000001 ≤ cap+j
  have go (a b c A B C : ℕ) (t : ℝ) (rt : ray t) (order : fits a b c)
      (params : (0 ≤ t ∧ t ≤ 1/2) ∧ 9/4 ≤ mixedVolume 2 (middleModelDegree A B C) 1 t ∧
        mixedVolume 2 (middleModelDegree A B C) 1 t ≤ mixedVolume 2 (middleModelDegree a b c) 1 t ∧
        middleFiltrationNumerator A B t ≤ middleFiltrationNumerator a b t)
      (margin : 0.4857 < middleModelDecreaseMargin A B C t α)
      (bound : middleTiltedCost A B C t α+0.000001 ≤ cap) :
      ∃ u, ray u ∧ ∀ j : ℝ, 0 ≤ j → cost j u+0.000001 ≤ cap+j := by
    obtain ⟨⟨ht,half⟩,base,vol,num⟩ := params
    obtain ⟨bigger,more⟩ := componentBounds t ht half order
    refine ⟨t,rt,?_⟩
    intro j hj
    have le := middleModelShortBound e h d A B C t α j ht half hj base (vol.trans bigger)
      (num.trans more) (by linarith)
    change cost j t ≤ middleTiltedCost A B C t α+j at le
    linarith
  rcases types with f | f | f | f | f | f | f | f | f
  case inl | inr.inl | inr.inr.inl | inr.inr.inr.inl | inr.inr.inr.inr.inl =>
    refine go _ _ _ 3 7 5 _ (Or.inl rfl) f ?_ ma ((le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..)))
    fin_cases i <;> norm_num [r,middleWindowRows,middleModelVolume,middleFiltrationNumerator]
  · refine go _ _ _ 4 5 5 _ (Or.inr (Or.inl rfl)) f ?_ mb ((le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..)))
    norm_num [middleModelVolume,middleFiltrationNumerator]
  · refine go _ _ _ 2 10 4 _ (Or.inr (Or.inr rfl)) f ?_ mc ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    norm_num [middleModelVolume,middleFiltrationNumerator]
  · refine go _ _ _ 2 9 12 _ (Or.inr (Or.inr rfl)) f ?_ md ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
    norm_num [middleModelVolume,middleFiltrationNumerator]
  · refine go _ _ _ 2 8 20 _ (Or.inr (Or.inr rfl)) f ?_ me ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
    norm_num [middleModelVolume,middleFiltrationNumerator]

end
end SquareFreeQuintic
