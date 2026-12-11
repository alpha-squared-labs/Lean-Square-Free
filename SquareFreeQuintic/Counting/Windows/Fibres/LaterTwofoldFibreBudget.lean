/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.CentralThreefoldBudget
public import SquareFreeQuintic.Geometry.Fibres.Direction.DirectionSurfaceDegree
public import SquareFreeQuintic.Counting.Windows.Budgets.ProjectedBlockBudget

/-! The curve projections of twofolds. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

def laterTwofoldCutoff : LaterWindowRow → ℝ
  | .centralLeft => 0.09999
  | .centralRight => 0.10045
  | .rightEndpoint => 0.126

theorem laterTwofoldCutoff_le (row : LaterWindowRow) (η j : ℝ) (hj : 0 ≤ j) :
    laterTwofoldCutoff row ≤ laterWindowExponents row η j 1 := by
  cases row
  · change (0.09999:ℝ) ≤ 0.09999+j/2
    linarith only [hj]
  · change (0.10045:ℝ) ≤ max 0.10045 (0.09002+0.100*(η-3/2))+j/2
    linarith only [hj,le_max_left 0.10045 (0.09002+0.100*(η-3/2))]
  · change (0.126:ℝ) ≤ max 0.126 (0.11678+(η-5/3)/10)+j/2
    linarith only [hj,le_max_left 0.126 (0.11678+(η-5/3)/10)]

theorem laterTwofoldExponents_le_one (row : LaterWindowRow) (η j : ℝ)
    (range : η ∈ laterWindowInterval row) (layer : j ≤ 1) :
    laterWindowExponents row η j 1 ≤ 1 := by
  cases row
  · change 0.09999+j/2 ≤ (1:ℝ)
    linarith
  · change max 0.10045 (0.09002+0.100*(η-3/2))+j/2 ≤ (1:ℝ)
    have hi : η ≤ (5:ℝ)/3 := range.2
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  · change max 0.126 (0.11678+(η-5/3)/10)+j/2 ≤ (1:ℝ)
    have hi : η ≤ (2.10:ℝ) := range.2
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)

theorem laterCurveFibreHeight (row : LaterWindowRow) (η : ℝ) (range : η ∈ laterWindowInterval row) :
    (η+(5-2*η))/5 ≤ (0.704:ℝ) := by
  have lo : (1.485:ℝ) ≤ η := by
    cases row
    · exact range.1
    · exact (by norm_num : (1.485:ℝ) ≤ 1.5).trans range.1
    · exact (by norm_num : (1.485:ℝ) ≤ 5/3).trans range.1
  linarith only [lo]

private theorem curveFibreSquareRootBudget (V w : ℝ) (e : ℕ) (he : 0 < e) (hw : 0.125 ≤ w)
    (volume : 8*(e:ℝ) ≤ V) :
    (3/2:ℝ)*0.704/√V - √(w/(e:ℝ)) < 0.09999 := by
  have er : (1:ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  have ep : 0 < (e:ℝ) := by linarith only [er]
  have en : 1 ≤ √(e:ℝ) := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using er)
  have es : 0 < √(e:ℝ) := Real.sqrt_pos.mpr ep
  have v : 2.828*√(e:ℝ) ≤ √V := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt ep.le]
    linarith only [volume,ep]
  have q : 0.353/√(e:ℝ) ≤ √(w/(e:ℝ)) := by
    rw [Real.sqrt_div (show 0 ≤ w by linarith)]
    exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by linarith only [hw])) es.le
  calc
    _ ≤ (3/2:ℝ)*0.704/(2.828*√(e:ℝ)) - 0.353/√(e:ℝ) :=
      sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by positivity) v) q
    _ = ((3/2:ℝ)*0.704/2.828-0.353)/√(e:ℝ) := by ring
    _ < 0.09999 := (div_lt_iff₀ es).mpr (by linarith only [en])

/-- The slope-one comparison applies to every right base curve and
to left base curves of degree at most three. -/
theorem laterTwofoldCurveFibreThreshold {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (row : LaterWindowRow) (right : Bool) (e : ℕ) (ep : 0 < e) (d : ℕ → ℕ)
    (dim : Algebra.trdeg ℂ K=2) (mixed : MixedDegrees D 2 d)
    (projected : projectedDegree (if right then D.b else D.a) 1 e)
    (small : right=false → e≤3) :
    (3/2:ℝ)*0.704/√(mixedVolume 2 d 1 1) - √(laterWindowGridWidth row/(e:ℝ)) <
      laterTwofoldCutoff row := by
  have w : (0.125:ℝ) ≤ laterWindowGridWidth row := by cases row <;> norm_num [laterWindowGridWidth]
  have ρ : (0.09999:ℝ) ≤ laterTwofoldCutoff row := by cases row <;> norm_num [laterTwofoldCutoff]
  apply lt_of_lt_of_le _ ρ
  cases right
  · obtain ⟨smallVolume,threeVolume⟩ := directionSurfaceWindowVolume D e d dim projected mixed
    by_cases three : e=3
    · subst e
      have v : (3.74:ℝ) ≤ √(mixedVolume 2 d 1 1) :=
        Real.le_sqrt_of_sq_le ((by norm_num : (3.74:ℝ)^2 ≤ 14).trans (threeVolume rfl))
      have q : (0.204:ℝ) ≤ √(laterWindowGridWidth row/(3:ℝ)) := by
        exact Real.le_sqrt_of_sq_le (by linarith only [w])
      exact (sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by norm_num) v)
        (by exact_mod_cast q)).trans_lt (by norm_num)
    · have two : e≤2 := by have := small rfl; omega
      exact curveFibreSquareRootBudget _ _ e ep w (smallVolume two).ge
  · have v := (cofactorFibreDegree D 2 e d (Or.inl rfl) dim projected mixed).2 1 one_pos
    have en : 0 ≤ (e:ℝ) := Nat.cast_nonneg _
    norm_num at v
    exact curveFibreSquareRootBudget _ _ e ep w (by linarith only [v,en])

/-- A left curve base of degree at least four is cut with its original
short integral block. The displacement in the right-hand cutoffs is
retained, including the layer allowance. -/
theorem laterTwofoldLeftBlockThreshold (row : LaterWindowRow) (η j : ℝ)
    (range : η ∈ laterWindowInterval row) (hj : 0 ≤ j) (e : ℕ) (he : 4 ≤ e) :
    projectedBlockThreshold 1 e ((η-4*laterWindowGridWidth row)/5+j+0.00001)+0.000001
      ≤ laterWindowExponents row η j 1 := by
  let h := (η-4*laterWindowGridWidth row)/5+j+0.00001
  have hn : 0 ≤ h := by
    cases row
    · have lo : (1.485:ℝ) ≤ η := range.1
      norm_num [h,laterWindowGridWidth]
      linarith
    · have lo : (1.5:ℝ) ≤ η := range.1
      norm_num [h,laterWindowGridWidth]
      linarith
    · have lo : (5:ℝ)/3 ≤ η := range.1
      norm_num [h,laterWindowGridWidth]
      linarith
  have er : (4:ℝ) ≤ e := by exact_mod_cast he
  have half : projectedBlockThreshold 1 e h ≤ h/2 := by
    unfold projectedBlockThreshold
    norm_num [Real.rpow_one]
    calc
      _ ≤ 2*h/4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) er
      _ = _ := by ring
  apply (add_le_add half (le_refl (0.000001:ℝ))).trans
  cases row
  · have hi : η ≤ (1.5:ℝ) := range.2
    change h/2+0.000001 ≤ 0.09999+j/2
    norm_num [h,laterWindowGridWidth]
    linarith only [hi]
  · change h/2+0.000001 ≤ max 0.10045 (0.09002+0.100*(η-3/2))+j/2
    have rhs := le_max_right (0.10045:ℝ) (0.09002+0.100*(η-3/2))
    norm_num [h,laterWindowGridWidth]
    linarith only [rhs]
  · change h/2+0.000001 ≤ max 0.126 (0.11678+(η-5/3)/10)+j/2
    have rhs := le_max_right (0.126:ℝ) (0.11678+(η-5/3)/10)
    norm_num [h,laterWindowGridWidth]
    linarith only [rhs]

end
end SquareFreeQuintic
