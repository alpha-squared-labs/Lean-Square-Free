/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterTwofoldFibreBudget
import all SquareFreeQuintic.Determinant.Taylor.Interpolation.BoundaryInterpolation

/-! The full-projection twofold rows. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

def laterTwofoldLargeDegree (row : LaterWindowRow) : ℕ :=
  if row=.rightEndpoint then 5 else 7

def laterTwofoldRay (row : LaterWindowRow) (l s : ℕ) : ℕ × ℕ :=
  match l,s with
  | 1,1 => if row=.rightEndpoint then (1,2) else (6,5)
  | 2,1 => if row=.rightEndpoint then (1,20) else (1,2)
  | 1,2 | 1,3 => if row=.rightEndpoint then (1,1) else (2,1)
  | 2,2 => match row with
    | .centralLeft => (4,3)
    | .centralRight => (6,5)
    | .rightEndpoint => (1,2)
  | 3,1 => (1,4)
  | _,_ => (2,3)

theorem laterTwofoldRayBounds (row : LaterWindowRow) (l s : ℕ) :
    let p := laterTwofoldRay row l s
    0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2≤21 ∧ (1/2:ℝ) ≤ (p.2:ℝ)/p.1 := by
  unfold laterTwofoldRay
  split <;> cases row <;> norm_num

def laterTwofoldTilt (row : LaterWindowRow) (l s : ℕ) : ℝ :=
  if row=.rightEndpoint then 0
  else if (l=1 ∨ l=2) ∧ s=2 then 1-6*laterWindowGridWidth row
  else if l=3 ∧ s=1 then 1/4
  else 0

def laterTwofoldGroups (row : LaterWindowRow) (l s : ℕ) : ℕ :=
  if row≠.rightEndpoint ∧ (l=1 ∨ l=2) ∧ s=1 then 2 else 1

def laterTwofoldContact (row : LaterWindowRow) (l s : ℕ) : ℝ :=
  let w := laterWindowGridWidth row
  if l=1 ∧ s≤3 then (2*(s:ℝ)+1)*w
  else if l=2 ∧ s=1 then 1
  else if l=2 ∧ s=2 then if row=.rightEndpoint then 1+w else 7*w
  else if l=3 ∧ s=1 then if row=.rightEndpoint then 1+w else max (6*w) (3/4+w)
  else if row=.rightEndpoint then 3*w*((l:ℝ)+s)
  else if l=3 ∧ s=2 then 1+3*w
  else if l+s=5 then 9*w
  else if l=4 ∧ s=2 then 2
  else if l+s=6 then 1+5*w
  else ((l:ℝ)+s)/3

def laterTwofoldSpatialOrder (row : LaterWindowRow) (l s : ℕ) (k : WindowTimeOrder l s) : ℕ :=
  let a := l-2*k.val
  let b := s-k.val
  if laterTwofoldLargeDegree row ≤ l+s then 2*(a+b) else centralThreefoldSpatialOrder a b

private theorem spatialInterpolationThree (l s : ℕ) :
    Interpolates 3 l s (centralThreefoldSpatialOrder l s) := by
  unfold centralThreefoldSpatialOrder
  split_ifs with pure left right special sixth small
  · rcases pure with rfl | rfl
    · simpa using (pureBoundaryUpper 3 0 s).2
    · simpa using (pureBoundaryUpper 3 l 0).1
  · subst l
    exact (singleBoundaryUpper 3 1 s).1
  · subst s
    exact rightLinearSliceInterpolation 3 l
  · obtain ⟨rfl,rfl⟩ := special
    exact table_fit 3 (by decide) 4 2 (by decide) (by decide)
  · rcases sixth with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact table_fit 3 (by decide) 2 4 (by decide) (by decide)
    · exact table_fit 3 (by decide) 3 3 (by decide) (by decide)
  · have rows : (l=2 ∧ s=2) ∨ (l=2 ∧ s=3) ∨ (l=3 ∧ s=2) := by omega
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact table_fit 3 (by decide) 2 2 (by decide) (by decide)
    · exact table_fit 3 (by decide) 2 3 (by decide) (by decide)
    · exact table_fit 3 (by decide) 3 2 (by decide) (by decide)
  · exact (twoToFourInterpolation l s).2.1

theorem laterTwofoldLayerInterpolation (row : LaterWindowRow) (l s : ℕ) (k : WindowTimeOrder l s) :
    Interpolates 3 (l-2*k.val) (s-k.val) (laterTwofoldSpatialOrder row l s k) ∨
      Interpolates 2 (l-2*k.val) (s-k.val) (laterTwofoldSpatialOrder row l s k) := by
  unfold laterTwofoldSpatialOrder
  split
  · exact Or.inr (twoToFourInterpolation ..).1
  · exact Or.inl (spatialInterpolationThree (l-2*k.val) (s-k.val))

private theorem laterTwofoldLargeParameters (row : LaterWindowRow) (l s : ℕ) (lp : 0<l) (sp : 0<s)
    (large : laterTwofoldLargeDegree row ≤ l+s) :
    laterTwofoldRay row l s=(2,3) ∧ laterTwofoldTilt row l s=0 ∧ laterTwofoldGroups row l s=1 ∧
      laterTwofoldContact row l s =
        (if row=.rightEndpoint then 3*laterWindowGridWidth row else 1/3)*((l:ℝ)+s) := by
  have total : 5 ≤ l+s := (show 5 ≤ laterTwofoldLargeDegree row by cases row <;> decide).trans large
  have ray : laterTwofoldRay row l s=(2,3) := by
    unfold laterTwofoldRay
    split <;> first | rfl | omega
  have oneSmall : ¬ (l=1 ∧ s≤3) := by omega
  have twoOne : ¬ (l=2 ∧ s=1) := by omega
  have twoTwo : ¬ (l=2 ∧ s=2) := by omega
  have threeOne : ¬ (l=3 ∧ s=1) := by omega
  have double : ¬ ((l=1 ∨ l=2) ∧ s=2) := by omega
  have groups : ¬ ((l=1 ∨ l=2) ∧ s=1) := by omega
  refine ⟨ray,by simp [laterTwofoldTilt,double,threeOne],by simp [laterTwofoldGroups,groups],?_⟩
  cases row <;> simp [laterTwofoldLargeDegree] at large
  all_goals
    simp [laterTwofoldContact,oneSmall,twoOne,twoTwo,threeOne]
  all_goals
    have threeTwo : ¬ (l=3 ∧ s=2) := by omega
    have fourTwo : ¬ (l=4 ∧ s=2) := by omega
    have five : l+s≠5 := by omega
    have six : l+s≠6 := by omega
    simp [threeTwo,fourTwo,five,six,div_eq_mul_inv,mul_comm]

theorem laterTwofoldTiltBounds (row : LaterWindowRow) (l s : ℕ) :
    0 ≤ laterTwofoldTilt row l s ∧ laterTwofoldTilt row l s < 1 := by
  unfold laterTwofoldTilt
  cases row <;> split_ifs <;> norm_num [laterWindowGridWidth]

theorem laterTwofoldContact_pos (row : LaterWindowRow) (l s : ℕ) (lp : 0<l) (sp : 0<s) :
    0 < laterTwofoldContact row l s := by
  unfold laterTwofoldContact
  cases row <;> split_ifs <;> norm_num [laterWindowGridWidth] <;> positivity

theorem laterTwofoldLayerWeight (row : LaterWindowRow) (l s : ℕ) (lp : 0<l) (sp : 0<s)
    (k : WindowTimeOrder l s) :
    (k.val:ℝ)*(1-laterTwofoldTilt row l s) +
      (laterTwofoldSpatialOrder row l s k:ℝ)*laterWindowGridWidth row ≤ laterTwofoldContact row l s := by
  have kk : k.val < min (l/2) s+1 := k.isLt
  by_cases large : laterTwofoldLargeDegree row ≤ l+s
  · obtain ⟨_,tilt,_,contact⟩ := laterTwofoldLargeParameters row l s lp sp large
    have degree : l-2*k.val+(s-k.val)+3*k.val=l+s := by omega
    have rest' : ((l-2*k.val:ℕ):ℝ)+((s-k.val:ℕ):ℝ)+3*(k.val:ℝ)=(l:ℝ)+s := by exact_mod_cast degree
    have nonneg : 0 ≤ ((l-2*k.val:ℕ):ℝ)+((s-k.val:ℕ):ℝ) := by positivity
    rw [tilt,contact]
    simp only [laterTwofoldSpatialOrder,ite_eq_left large,sub_zero,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    cases row <;> norm_num [laterWindowGridWidth] <;> linarith only [rest',nonneg,Nat.cast_nonneg (α := ℝ) k.val]
  · have small : l+s ≤ 6 := by cases row <;> simp [laterTwofoldLargeDegree] at large <;> omega
    cases row <;> simp [laterTwofoldLargeDegree] at large
    all_goals
      have lh : l ≤ 6 := by omega
      have sh : s ≤ 6 := by omega
      interval_cases l <;> interval_cases s <;> try (exfalso; omega)
      all_goals fin_cases k <;>
        norm_num [laterTwofoldTilt,laterTwofoldContact,laterTwofoldSpatialOrder,laterTwofoldLargeDegree,
          centralThreefoldSpatialOrder,rightLinearSliceDegree,laterWindowGridWidth,min_def,max_def]

private def laterTwofoldLowerRoots (row : LaterWindowRow) (l s : ℕ) : ℝ × ℝ :=
  match l,s with
  | 1,1 => if row=.rightEndpoint then (4.582,1.632) else (2.718,1.48)
  | 2,1 => if row=.rightEndpoint then (41.964,1) else (5.744,1)
  | 1,2 => if row=.rightEndpoint then (3.741,1.264) else (2.73861,1.09544)
  | 1,3 => if row=.rightEndpoint then (4.358,1.069) else (3.240,0.969)
  | 2,2 => match row with
    | .centralLeft => (3.64005,0.92582)
    | .centralRight => (3.844,0.925)
    | .rightEndpoint => (6.480,0.942)
  | 3,1 => (11.704,0.906)
  | 3,2 => (6.041,0.828)
  | 4,2 => (6.633,0.707)
  | _,_ => if l+s=5 then (5.958,0.854) else (6.480,0.753)

set_option maxHeartbeats 2500000 in
private theorem laterTwofoldFinitePowers (row : LaterWindowRow) (l s : ℕ) (lp : 0<l) (sp : 0<s)
    (small : l+s < laterTwofoldLargeDegree row) :
    let p := laterTwofoldRay row l s
    let t : ℝ := (p.2:ℝ)/p.1
    let V := pairedVolume 2 l s 1 t
    let ξ := laterTwofoldTilt row l s
    let D := laterTwofoldContact row l s
    let v := (laterTwofoldLowerRoots row l s).1
    let q := (laterTwofoldLowerRoots row l s).2
    let g : ℝ := if laterTwofoldGroups row l s=1 then 1 else 1.414
    0 < v ∧ 0 ≤ q ∧ 0 ≤ g ∧ v^2 ≤ V ∧ q^2*D ≤ 1-ξ ∧ g^2 ≤ (laterTwofoldGroups row l s:ℝ) ∧
      (3/2)*(laterPairedHeight row t-ξ*((l*t^2+s*t)/V)) <
        (laterTwofoldCutoff row*g+laterWindowGridWidth row*q)*v := by
  have total : l+s ≤ 6 := by cases row <;> simp [laterTwofoldLargeDegree] at small <;> omega
  cases row <;> simp [laterTwofoldLargeDegree] at small
  all_goals
    have lh : l ≤ 6 := by omega
    have sh : s ≤ 6 := by omega
    interval_cases l <;> interval_cases s <;> try (exfalso; omega)
    all_goals
      norm_num [laterTwofoldLowerRoots,laterTwofoldGroups,laterTwofoldRay,laterTwofoldTilt,laterTwofoldContact,
        laterWindowGridWidth,laterPairedHeight,laterWindowLower,pairedVolume,laterTwofoldCutoff,max_def]

/-- The full-projection comparisons at the original block heights.
The central `(1,1)` and `(2,1)` rows use degree two of the paired field. -/
theorem laterTwofoldThreshold (row : LaterWindowRow) (l s : ℕ) (lp : 0<l) (sp : 0<s) :
    let p := laterTwofoldRay row l s
    let t : ℝ := (p.2:ℝ)/p.1
    jointThreshold 2 (pairedVolume 2 l s 1 t) (laterPairedHeight row t)
      (laterTwofoldTilt row l s) (filtrationMean (pairedVolume 2 l s) t)
      (laterWindowGridWidth row) (laterTwofoldContact row l s) /
        (laterTwofoldGroups row l s:ℝ)^(1/2:ℝ) < laterTwofoldCutoff row := by
  intro p t
  let w := laterWindowGridWidth row
  let D := laterTwofoldContact row l s
  let ξ := laterTwofoldTilt row l s
  let V := pairedVolume 2 l s 1 t
  let ρ := laterTwofoldCutoff row
  let h := laterPairedHeight row t
  have w0 : 0 ≤ w := by cases row <;> norm_num [w,laterWindowGridWidth]
  have ρ0 : 0 ≤ ρ := by cases row <;> norm_num [ρ,laterTwofoldCutoff]
  have Dp : 0 < D := laterTwofoldContact_pos row l s lp sp
  have ξ1 : ξ ≤ 1 := (laterTwofoldTiltBounds row l s).2.le
  have kp : 0 < (laterTwofoldGroups row l s:ℝ) := by unfold laterTwofoldGroups; split <;> norm_num
  by_cases small : l+s < laterTwofoldLargeDegree row
  · let v := (laterTwofoldLowerRoots row l s).1
    let q := (laterTwofoldLowerRoots row l s).2
    let g : ℝ := if laterTwofoldGroups row l s=1 then 1 else 1.414
    obtain ⟨vp,q0,g0,vol,save,groups,margin⟩ := laterTwofoldFinitePowers row l s lp sp small
    have ht : (1/2:ℝ) ≤ t := (laterTwofoldRayBounds row l s).2.2.2
    rw [(pairedWindowFiltrationMeans l s t ht).1]
    exact windowThresholdFromPowers 2 V h ξ _ w D _ ρ _ v q g (by decide)
      ((pow_pos vp 2).trans_le vol) Dp kp ξ1 w0 ρ0 vp.le q0 g0 vol save groups le_rfl
      (by
        change (1+1/(2:ℝ))*(h-ξ*_) < (ρ*g+w*q)*v
        rw [show (1+1/(2:ℝ))=3/2 by norm_num]
        exact margin)
  · have large := Nat.le_of_not_gt small
    obtain ⟨ray,eqξ,eqk,eqD⟩ := laterTwofoldLargeParameters row l s lp sp large
    have eqt : t=3/2 := by norm_num [t,p,ray]
    have volume : 7*((l:ℝ)+s) ≤ V := by
      norm_num [V,eqt,pairedVolume]
      linarith only [Nat.cast_nonneg (α := ℝ) l]
    have Vp : 0 < V := by
      have : 0 < (l:ℝ)+s := by exact_mod_cast (show 0 < l+s by omega)
      linarith only [this,volume]
    change jointThreshold 2 V h ξ _ w D / _ < ρ
    rw [show ξ=0 from eqξ,eqk,Nat.cast_one,Real.one_rpow,div_one]
    have test (v q : ℝ) (v0 : 0 ≤ v) (q0 : 0 ≤ q) (vol : v^2 ≤ V)
        (ratio : q^2*(if row=.rightEndpoint then 3*w else 1/3) ≤ 7) (margin : (3/2)*h < ρ*v+w*q) :
        jointThreshold 2 V h 0 (filtrationMean (pairedVolume 2 l s) t) w D < ρ :=
      untiltedWindowThresholdFromPowers 2 V h _ w D ρ h v q (by decide) Vp Dp w0 ρ0 v0 q0 vol
        (by
          rw [show D=(if row=.rightEndpoint then 3*w else 1/3)*((l:ℝ)+s) from eqD,← mul_assoc]
          exact (mul_le_mul_of_nonneg_right ratio (by positivity)).trans volume)
        le_rfl (by convert margin using 1; norm_num)
    cases row
    · apply test 7 4.58 (by norm_num) (by norm_num)
      · have n : (7:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 7≤l+s from large)
        linarith only [n,volume]
      · norm_num
      · norm_num [h,eqt,ρ,w,laterTwofoldCutoff,laterWindowGridWidth,laterPairedHeight,laterWindowLower]
    · apply test 7 4.58 (by norm_num) (by norm_num)
      · have n : (7:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 7≤l+s from large)
        linarith only [n,volume]
      · norm_num
      · norm_num [h,eqt,ρ,w,laterTwofoldCutoff,laterWindowGridWidth,laterPairedHeight,laterWindowLower]
    · apply test 5.916 4.32 (by norm_num) (by norm_num)
      · have n : (5:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 5≤l+s from large)
        linarith only [n,volume]
      · norm_num [w,laterWindowGridWidth]
      · norm_num [h,eqt,ρ,w,laterTwofoldCutoff,laterWindowGridWidth,laterPairedHeight,laterWindowLower]

end
end SquareFreeQuintic
