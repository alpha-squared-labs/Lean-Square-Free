/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowBudget

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- Increasing the volume above B₀ decreases the cost
if KB₀ ≥ 3C. The proof includes C=0 and B=B₀. -/
theorem middleTiltedVolumeComparison {K C B₀ B : ℝ} (h₀ : 0 < B₀) (hB : B₀ ≤ B)
    (hC : 0 ≤ C) (hm : 3*C ≤ K*B₀) :
    (K-C/B)/Real.sqrt B ≤ (K-C/B₀)/Real.sqrt B₀ := by
  let x := Real.sqrt B₀
  let y := Real.sqrt B
  have xp : 0 < x := Real.sqrt_pos.2 h₀
  have yp : 0 < y := Real.sqrt_pos.2 (h₀.trans_le hB)
  have xy : x ≤ y := Real.sqrt_le_sqrt hB
  have xx : x^2 = B₀ := Real.sq_sqrt h₀.le
  have yy : y^2 = B := Real.sq_sqrt (h₀.le.trans hB)
  have sum : y^2+x*y+x^2 ≤ 3*y^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr xy) yp.le,xx,yy]
  rw [← xx] at hm
  have factor : C*(y^2+x*y+x^2) ≤ K*x^2*y^2 := by
    calc C*(y^2+x*y+x^2) ≤ C*(3*y^2) := mul_le_mul_of_nonneg_left sum hC
      _ ≤ K*x^2*y^2 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg y)]
  change (K-C/B)/y ≤ (K-C/B₀)/x
  rw [← xx,← yy,div_le_div_iff₀ yp xp]
  field_simp [xp.ne',yp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr factor)]

/-- The numerator of the correction to t/3. -/
def middleFiltrationNumerator (e h : ℕ) (t : ℝ) : ℝ :=
  e*(2/3*t*(1-t)*(1-2*t))+h*(1/3*t^2*(1-2*t))

/-- The actual short-lattice cost in every layer is dominated by
the chosen model plus j. The geometric inputs are the two
separate comparisons, on volume and on the filtration numerator. -/
theorem middleModelShortBound (e h d e₀ h₀ d₀ : ℕ) (t α j : ℝ)
    (ht : 0 ≤ t) (half : t ≤ 1/2) (hj : 0 ≤ j)
    (base : 9/4 ≤ mixedVolume 2 (middleModelDegree e₀ h₀ d₀) 1 t)
    (volume : mixedVolume 2 (middleModelDegree e₀ h₀ d₀) 1 t ≤ mixedVolume 2 (middleModelDegree e h d) 1 t)
    (num : middleFiltrationNumerator e₀ h₀ t ≤ middleFiltrationNumerator e h t)
    (margin : 0 ≤ middleModelDecreaseMargin e₀ h₀ d₀ t α) :
    shortLatticeThreshold 2 (middleModelDegree e h d)
      (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t ≤ middleTiltedCost e₀ h₀ d₀ t α+j := by
  let U := leftWindowGridWeight α
  let V := leftWindowGridWeight (5-2*α)
  let S := 2*U+V
  let B := (e:ℝ)+2*h*t+d*t^2
  let B₀ := (e₀:ℝ)+2*h₀*t+d₀*t^2
  let N := middleFiltrationNumerator e h t
  let N₀ := middleFiltrationNumerator e₀ h₀ t
  let K := U+t*V-S*t/3
  have vol (a b c : ℕ) : mixedVolume 2 (middleModelDegree a b c) 1 t = (a:ℝ)+2*b*t+c*t^2 := by
    simp [middleModelVolume]
  rw [vol] at base
  simp only [vol] at volume
  have positive₀ : 0 < B₀ := lt_of_lt_of_le (by norm_num : (0:ℝ)<9/4) base
  have positive : 0 < B := positive₀.trans_le volume
  have spos : 0 ≤ S := by dsimp [S,U,V,leftWindowGridWeight]; linarith
  have npos : 0 ≤ N₀ := by
    have a : 0 ≤ 1-t := by linarith
    have b : 0 ≤ 1-2*t := by linarith
    dsimp [N₀,middleFiltrationNumerator]
    positivity
  have monotone := middleTiltedVolumeComparison positive₀ volume (mul_nonneg spos npos)
    (show 3*(S*N₀) ≤ K*B₀ by
      change 0 ≤ K*B₀-3*S*N₀ at margin
      linarith)
  have nterm : S*N₀/B ≤ S*N/B := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left num spos) positive.le
  have cmp := div_le_div_of_nonneg_right (sub_le_sub_left nterm K) (Real.sqrt_nonneg B)
  have shrink : (3/2:ℝ)*(K-S*N/B)/Real.sqrt B ≤ (3/2:ℝ)*(K-S*N₀/B₀)/Real.sqrt B₀ := by
    simpa only [← mul_div_assoc] using
      (mul_le_mul_of_nonneg_left (cmp.trans monotone) (by norm_num : (0:ℝ) ≤ 3/2))
  have size : 3/2 ≤ Real.sqrt B := by
    nlinarith [Real.sqrt_nonneg B,Real.sq_sqrt positive.le,show 9/4 ≤ B from base.trans volume]
  have correction : 0 ≤ N/B := div_nonneg (npos.trans num) positive.le
  have layer : (3/2:ℝ)*(j-3*j*(N/B))/Real.sqrt B ≤ j := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 positive)).mpr
    nlinarith [mul_nonneg hj correction,mul_le_mul_of_nonneg_left size hj]
  rw [middleTiltedCost,shortLatticeThreshold,shortLatticeThreshold,
    middleModelFiltrationMean _ _ _ t half positive.ne',middleModelFiltrationMean _ _ _ t half positive₀.ne']
  simp only [vol,Nat.cast_ofNat,← Real.sqrt_eq_rpow]
  change (1+1/(2:ℝ))*(U+j+t*(V+j)-(2*(U+j)+(V+j))*(t/3+N/B))/Real.sqrt B ≤
    (1+1/(2:ℝ))*(U+t*V-S*(t/3+N₀/B₀))/Real.sqrt B₀+j
  calc
    _ = (3/2:ℝ)*(K-S*N/B)/Real.sqrt B + (3/2:ℝ)*(j-3*j*(N/B))/Real.sqrt B := by dsimp [K,S]; ring
    _ ≤ (3/2:ℝ)*(K-S*N₀/B₀)/Real.sqrt B₀+j := add_le_add shrink layer
    _ = _ := by dsimp [K]; ring

/-- The strict margin for a fixed model persists along the whole
segment since KB₀−3C is affine in α. -/
theorem middleModelMarginBetween (e h d : ℕ) (t lo hi α cap : ℝ) (hlo : lo ≤ α) (hhi : α ≤ hi)
    (a : cap < middleModelDecreaseMargin e h d t lo) (b : cap < middleModelDecreaseMargin e h d t hi) :
    cap < middleModelDecreaseMargin e h d t α := by
  let M := middleModelDecreaseMargin e h d t
  have cv : ConvexOn ℝ Set.univ (fun x => -M x) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u v _ _ total
    rw [show u=1-v by linarith]
    dsimp [M,middleModelDecreaseMargin,leftWindowGridWeight]
    apply le_of_eq
    ring
  have seg : α ∈ segment ℝ lo hi := by rw [segment_eq_Icc (hlo.trans hhi)]; exact ⟨hlo,hhi⟩
  have bound := cv.le_on_segment (Set.mem_univ _) (Set.mem_univ _) seg
  have endpoint : max (-M lo) (-M hi) < -cap := max_lt (neg_lt_neg a) (neg_lt_neg b)
  exact neg_lt_neg_iff.mp (lt_of_le_of_lt bound endpoint)

end
end SquareFreeQuintic
