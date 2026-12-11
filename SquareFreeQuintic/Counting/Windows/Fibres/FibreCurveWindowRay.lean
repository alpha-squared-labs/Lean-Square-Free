/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Direction.DirectionSurfaceDegree
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorSurfaceDegree
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow

/-! The curve-base comparisons at the original block heights. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem fibreCurveHalfRayThreshold (e : ℕ) (B : ℝ) (he : 0 < e)
    (vol : (5/2:ℝ)*e ≤ B) :
    (3/4:ℝ)/√B - √(0.15605/(e:ℝ)) < 0.0837 := by
  have ep : (0:ℝ) < e := Nat.cast_pos.mpr he
  have one : 1 ≤ √(e:ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast he)
  have zp : 0 < √(e:ℝ) := Real.sqrt_pos.mpr ep
  have base : (1.58:ℝ)*√(e:ℝ) ≤ √B := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt ep.le]
    nlinarith only [vol,ep]
  have saving : (0.395:ℝ)/√(e:ℝ) ≤ √(0.15605/(e:ℝ)) := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 0.15605)]
    exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by norm_num)) zp.le
  calc
    _ ≤ (3/4:ℝ)/((1.58:ℝ)*√(e:ℝ)) - (0.395:ℝ)/√(e:ℝ) :=
      sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by positivity) base) saving
    _ = ((3/4:ℝ)/1.58 - 0.395)/√(e:ℝ) := by
      field_simp [zp.ne']
    _ < 0.0837 := (div_lt_iff₀ zp).mpr (by nlinarith only [one])

private theorem fibreCurveThirdDegreeThreshold (B : ℝ) (vol : 14 ≤ B) :
    (9/8:ℝ)/√B - √(0.15605/3) < 0.0837 := by
  have base : (3.74:ℝ) ≤ √B := Real.le_sqrt_of_sq_le ((by norm_num : (3.74:ℝ)^2 ≤ 14).trans vol)
  have saving : (0.228:ℝ) ≤ √(0.15605/3) := Real.le_sqrt_of_sq_le (by norm_num)
  apply lt_of_le_of_lt (sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by norm_num) base) saving)
  norm_num

private theorem fibreCurveWindowFloor (row : LowMiddleWindowRow) (η j : ℝ) (hj : 0 ≤ j) :
    (0.0837:ℝ) ≤ windowParentRowExponents row η j 1 := by
  cases row with
  | low =>
    change (0.0837:ℝ) ≤ 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0+j
    have h : 0 ≤ max (η-1.16) 0 := le_max_right ..
    linarith
  | middle i =>
    change (0.0837:ℝ) ≤ middleSurfaceExponent (middleWindowRows i).tSurface η+j
    have h : (0.0837:ℝ) ≤ middleSurfaceExponent (middleWindowRows i).tSurface η :=
      (le_max_left ..).trans (le_max_left ..)
    linarith

/-- Choose the ray for a curve base on an actual surface. This includes
every right curve base, the left degrees one and two, and left degree
three in the middle window. The comparison uses the uniform centre bound e. -/
theorem fibreCurveWindowRay {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ K = 2) (mixed : MixedDegrees D 2 d)
    (row : LowMiddleWindowRow) (right : Bool) (e : ℕ) (he : 0 < e)
    (proj : projectedDegree (if right then D.b else D.a) 1 e)
    (small : right = false → e ≤ 2 ∨ e = 3 ∧ row ≠ .low) :
    ∃ (a b : ℕ) (h : ℝ), 0 < a ∧ 0 < b ∧
      (3/2:ℝ)*h/√(mixedVolume 2 d 1 ((b:ℝ)/a)) - √(0.15605/(e:ℝ)) < 0.0837 ∧
      ∀ η j : ℝ, windowParentRowContains row η → 0 ≤ j →
        (η+((b:ℝ)/a)*(5-2*η))/5 ≤ h ∧ (0.0837:ℝ) ≤ windowParentRowExponents row η j 1 := by
  let halfVolume := mixedVolume 2 d 1 (1/2)
  have half (vol : (5/2:ℝ)*e ≤ halfVolume) :
      (3/2:ℝ)*(1/2)/√halfVolume - √(0.15605/(e:ℝ)) < 0.0837 ∧
      ∀ η j : ℝ, windowParentRowContains row η → 0 ≤ j →
        (η+(1/2:ℝ)*(5-2*η))/5 ≤ 1/2 ∧ (0.0837:ℝ) ≤ windowParentRowExponents row η j 1 := by
    refine ⟨?_,fun η j _ hj => ⟨by linarith,fibreCurveWindowFloor row η j hj⟩⟩
    rw [show (3/2:ℝ)*(1/2)=3/4 by norm_num]
    exact fibreCurveHalfRayThreshold e halfVolume he vol
  cases right
  · rcases small rfl with lowDegree | ⟨rfl,rowMiddle⟩
    · have vol : (5/2:ℝ)*e ≤ halfVolume := by
        obtain ⟨pure,mix⟩ := directionFibreMixedDegrees D 1 e d dim proj mixed
        have self := (directionSurfaceSmallDegree D e d dim proj mixed).1 lowDegree
        norm_num [halfVolume,mixedVolume,Finset.sum_range_succ,Nat.choose,pure,mix,self]
        linarith
      exact ⟨2,1,1/2,by decide,by decide, by simpa only [Nat.cast_one,Nat.cast_ofNat,halfVolume] using half vol⟩
    · have vol := (directionSurfaceWindowVolume D 3 d dim proj mixed).2 rfl
      refine ⟨1,1,3/4,by decide,by decide,?_,
        fun η j contains hj => ⟨?_,fibreCurveWindowFloor row η j hj⟩⟩
      · simpa only [Nat.cast_one,Nat.cast_ofNat,div_one,show (3/2:ℝ)*(3/4)=9/8 by norm_num] using
          fibreCurveThirdDegreeThreshold _ vol
      · cases row with
        | low => exact (rowMiddle rfl).elim
        | middle i =>
          have lo : (1.2501:ℝ) ≤ η := by
            have h := middleWindowRowSide i contains
            split at h <;> linarith [h.1]
          norm_num
          linarith
  · have vol : (5/2:ℝ)*e ≤ halfVolume := by
      have h := (cofactorSurfaceSelfIntersection D e d dim proj mixed).2.2
      dsimp only [halfVolume]
      linarith [Nat.cast_nonneg (α := ℝ) e]
    exact ⟨2,1,1/2,by decide,by decide, by simpa only [Nat.cast_one,Nat.cast_ofNat,halfVolume] using half vol⟩

end
end SquareFreeQuintic
