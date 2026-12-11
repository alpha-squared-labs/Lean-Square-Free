/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowLayerBudget
public import SquareFreeQuintic.Counting.Windows.Sections.CubicWindowBudget

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The five successive local thresholds, from the curve upwards.
Both highest stages may use the same cumulative cap. -/
def lowWindowLayerExponents (η j : ℝ) : Fin 5 → ℝ :=
  let U := leftWindowGridWeight η
  let V := leftWindowGridWeight (5-2*η)
  let B₁ := max ((2*U+V)/8) (min U (V/5)+0.000001)
  let B₂ := 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0
  let B₅ := if η ≤ 1.16 then max 0.061 (0.0676-0.047*(1.16-η)) else 0.06825
  ![B₁+j,B₂+j,lowThreefoldExponent η,B₅,B₅]

/-- The complete cumulative comparison on the two real subintervals
with the original 10⁻⁶ curve buffer and the −3j saving. -/
theorem lowWindowLayerBudget (η j : ℝ) (_left : 1 ≤ η) (right : η ≤ 1.2501) (hj : 0 ≤ j) :
    layerBudget (4*0.15605) j (lowWindowLayerExponents η j) ≤
      (if η ≤ 1.16 then 0.99575 else 0.99975)-3*j := by
  let U := leftWindowGridWeight η
  let V := leftWindowGridWeight (5-2*η)
  let B₁ := max ((2*U+V)/8) (min U (V/5)+0.000001)
  let B₂ := 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0
  let B₃ := lowThreefoldExponent η
  let B₅ : ℝ := if η ≤ 1.16 then max 0.061 (0.0676-0.047*(1.16-η)) else 0.06825
  have threeLo : 0.06825 ≤ B₃ := le_max_left ..
  have threeHi : B₃ ≤ 0.06865 := max_le (by norm_num) (min_le_left ..)
  have twoLo : 0.08385 ≤ B₂ := by
    dsimp [B₂]; have := le_max_right (η-1.16) 0; linarith
  have h₅ : B₅ ≤ B₃ := by
    dsimp [B₅]; split_ifs with h
    · exact (max_le (by norm_num : (0.061:ℝ) ≤ 0.06825) (by linarith)).trans threeLo
    · exact threeLo
  have h₂ : B₃ ≤ B₂+j := by linarith
  have S : (2*U+V)/8 ≤ 0.08385 := by dsimp [U,V,leftWindowGridWeight]; linarith
  rw [lowWindowLayerExponents,fiveStageLayerBudget]
  change _+max (max (max (max B₅ B₅) B₃) (B₂+j)) (B₁+j) ≤ _
  rw [max_self,max_eq_right h₅,max_eq_right h₂]
  change 4*0.15605-5*j+B₅+B₅+B₃+(B₂+j)+max (B₂+j) (B₁+j) ≤ _
  by_cases side : η ≤ 1.16
  · rw [ite_eq_left side]
    have two : B₂=0.08385 := by simp [B₂,max_eq_right (by linarith : η-1.16 ≤ 0)]
    have five : B₅=max 0.061 (0.0676-0.047*(1.16-η)) := ite_eq_left side
    rw [two,five]
    have cases₁ : B₁ = (2*U+V)/8 ∨ B₁ = min U (V/5)+0.000001 := max_choice ..
    have casesMax : max (0.08385+j) (B₁+j) = 0.08385+j ∨ max (0.08385+j) (B₁+j) = B₁+j := max_choice ..
    rcases le_total (0.0676-0.047*(1.16-η)) 0.061 with flat | slope
    · rw [max_eq_left flat]
      have small : min U (V/5) ≤ (η-4*0.15605)/5+0.00001 := min_le_left ..
      rcases casesMax with h | h <;> rw [h]
      · linarith
      · rcases cases₁ with h | h <;> linarith
    · rw [max_eq_right slope]
      have small : min U (V/5) ≤ ((5-2*η-4*0.15605)/5+0.00001)/5 := min_le_right ..
      rcases casesMax with h | h <;> rw [h]
      · linarith
      · rcases cases₁ with h | h <;> linarith
  · rw [ite_eq_right side]
    have one : B₁ ≤ B₂ := by
      apply max_le (S.trans twoLo)
      have small := min_le_right U (V/5)
      dsimp [V,leftWindowGridWeight] at small ⊢
      linarith
    rw [max_eq_left (show B₁+j ≤ B₂+j by linarith)]
    have five : B₅=0.06825 := ite_eq_right side
    rw [five]
    dsimp [B₂,B₃,lowThreefoldExponent]
    rw [max_eq_left (by linarith : 0 ≤ η-1.16)]
    by_cases pivot : η ≤ 1.245
    · rw [max_eq_left (by linarith : 0 ≤ 1.245-η),max_eq_right (by linarith : η-1.245 ≤ 0)]
      have line := min_le_right (0.06865:ℝ) (0.06831+0.017*(1.245-η)-0.016*0)
      rcases le_total (0.06825:ℝ) (min 0.06865 (0.06831+0.017*(1.245-η)-0.016*0)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · rw [max_eq_right (by linarith : 1.245-η ≤ 0),max_eq_left (by linarith : 0 ≤ η-1.245)]
      have line := min_le_right (0.06865:ℝ) (0.06831+0.017*0-0.016*(η-1.245))
      rcases le_total (0.06825:ℝ) (min 0.06865 (0.06831+0.017*0-0.016*(η-1.245))) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith

end
end SquareFreeQuintic
