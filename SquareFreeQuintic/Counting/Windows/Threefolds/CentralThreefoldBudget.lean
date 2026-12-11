/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterSurfaceFibreBudget
public import SquareFreeQuintic.Counting.Windows.Budgets.PairedWindowMeans
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.RightLinearInterpolation
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLargeBudget
public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLayers

/-! The full-projection threefold comparisons. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

def centralWindowRow (left : Bool) : LaterWindowRow :=
  if left then .centralLeft else .centralRight

def laterWindowLower : LaterWindowRow → ℝ
  | .centralLeft => 1.485
  | .centralRight => 1.5
  | .rightEndpoint => 5/3

/-- Pad a neighbourhood of each point of the interval by `10⁻⁴`
in both directions. At `t ≥ 1/2` the maximum is at the left endpoint. -/
def laterPairedHeight (row : LaterWindowRow) (t : ℝ) : ℝ :=
  (laterWindowLower row+0.0001 + t*(5-2*(laterWindowLower row-0.0001)))/5

theorem laterPairedHeight_bound (row : LaterWindowRow) {η t : ℝ}
    (window : η ∈ laterWindowInterval row) (ht : 1/2 ≤ t) :
    (η+0.0001+t*(5-2*(η-0.0001)))/5 ≤ laterPairedHeight row t := by
  have lo : laterWindowLower row ≤ η := by cases row <;> exact window.1
  unfold laterPairedHeight
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 2*t-1 by linarith)]

/-- The central rows use only the rays `t = 1` and `t = 3/2`. -/
def centralThreefoldRay (left : Bool) (l s : ℕ) : ℕ × ℕ :=
  if (l=1 ∧ (s≤2 ∨ (left=true ∧ s=3))) ∨ (left=true ∧ l=2 ∧ s=2)
    then (1,1) else (2,3)

theorem centralThreefoldRay_cases (left : Bool) (l s : ℕ) :
    centralThreefoldRay left l s=(1,1) ∨ centralThreefoldRay left l s=(2,3) := by
  unfold centralThreefoldRay
  split <;> simp

/-- Spatial interpolation on the surviving bidegree of one time layer. -/
def centralThreefoldSpatialOrder (l s : ℕ) : ℕ :=
  if l=0 ∨ s=0 then l+s
  else if l=1 then 2*s+1
  else if s=1 then rightLinearSliceDegree l
  else if l=4 ∧ s=2 then 10
  else if (l=2 ∧ s=4) ∨ (l=3 ∧ s=3) then 11
  else if l+s≤5 then 2*(l+s)-1
  else 2*(l+s)+(min l s-1)

theorem centralThreefoldSpatialInterpolation (l s : ℕ) :
    Interpolates 4 l s (centralThreefoldSpatialOrder l s) ∨
      Interpolates 3 l s (centralThreefoldSpatialOrder l s) := by
  unfold centralThreefoldSpatialOrder
  split_ifs with pure left right special sixth small
  · rcases pure with rfl | rfl
    · exact Or.inl (by simpa using (pureBoundaryUpper 4 0 s).2)
    · exact Or.inl (by simpa using (pureBoundaryUpper 4 l 0).1)
  · subst l
    exact Or.inl (singleBoundaryUpper 4 1 s).1
  · subst s
    exact Or.inl (rightLinearSliceInterpolation 4 l)
  · obtain ⟨rfl,rfl⟩ := special
    exact Or.inl (interpolationTable (4,2,10) (by decide))
  · rcases sixth with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (interpolationTable (2,4,11) (by decide))
    · exact Or.inl (interpolationTable (3,3,11) (by decide))
  · have rows : (l=2 ∧ s=2) ∨ (l=2 ∧ s=3) ∨ (l=3 ∧ s=2) := by omega
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (interpolationTable (2,2,7) (by decide))
    · exact Or.inl (interpolationTable (2,3,9) (by decide))
    · exact Or.inl (interpolationTable (3,2,9) (by decide))
  · exact Or.inr (twoToFourInterpolation l s).2.1

private theorem centralThreefoldSpatialOrder_le (l s : ℕ) :
    2*centralThreefoldSpatialOrder l s ≤ 5*(l+s) := by
  unfold centralThreefoldSpatialOrder
  split_ifs with pure left right special sixth small
  · omega
  · omega
  · subst s
    unfold rightLinearSliceDegree
    split_ifs <;> omega
  · omega
  · omega
  · omega
  · have : 2*min l s ≤ l+s := by omega
    omega

def centralThreefoldTilt (left : Bool) (l s : ℕ) : ℝ :=
  let w := laterWindowGridWidth (centralWindowRow left)
  if l=2 ∧ s=1 then 1-5*w
  else if l=3 ∧ s=1 then 1/4
  else if (l=2 ∧ s=2) ∨ (left=true ∧ l=3 ∧ s=2) then 1-6*w
  else if left=true ∧ l=4 ∧ s=2 then 1-5*w
  else 0

/-- The two special small bidegrees can use two independent groups of
columns when the paired projection has degree at least two. -/
def centralThreefoldColumnGroups (l s : ℕ) : ℕ :=
  if (l=1 ∨ l=2) ∧ s=1 then 2 else 1

def centralThreefoldContact (left : Bool) (l s : ℕ) : ℝ :=
  let w := laterWindowGridWidth (centralWindowRow left)
  if l+s≤3 ∨ l=1 ∧ s=3 then (2*(s:ℝ)+1)*w + (if l=2 then 2*w else 0)
  else if l=2 ∧ s=2 then 7*w
  else if l=3 ∧ s=1 then max (6*w) (3/4+w)
  else if l+s=5 then if left then 9*w else 1.45
  else if l+s=6 then if left then (if l=4 then 10*w else 1+5*w) else 2.1
  else if left=true ∧ l+s=7 then (if min l s=3 then 16 else 15)*w
  else if left=true ∧ l+s=8 then 19*w
  else ((5/2)*w)*((l:ℝ)+s)

private theorem centralThreefoldLargeParameters (left : Bool) (l s : ℕ) (sp : 0 < s)
    (large : (if left then 9 else 7) ≤ l+s) :
    centralThreefoldRay left l s=(2,3) ∧ centralThreefoldTilt left l s=0 ∧
      centralThreefoldContact left l s=((5/2)*laterWindowGridWidth (centralWindowRow left))*((l:ℝ)+s) ∧
      centralThreefoldColumnGroups l s=1 := by
  cases left <;> simp at large
  all_goals
    have eleven : ¬ (l=1 ∧ s≤2) := by omega
    have thirteen : ¬ (l=1 ∧ s=3) := by omega
    have twoone : ¬ (l=2 ∧ s=1) := by omega
    have twotwo : ¬ (l=2 ∧ s=2) := by omega
    have threone : ¬ (l=3 ∧ s=1) := by omega
    have threetwo : ¬ (l=3 ∧ s=2) := by omega
    have fourtwo : ¬ (l=4 ∧ s=2) := by omega
    have small : ¬ l+s≤3 := by omega
    have five : l+s≠5 := by omega
    have six : l+s≠6 := by omega
    have groups : ¬ ((l=1 ∨ l=2) ∧ s=1) := by omega
    have ray : ¬ (l=1 ∧ (s≤2 ∨ s=3)) := by omega
    simp [centralThreefoldRay,centralThreefoldTilt,centralThreefoldContact,centralThreefoldColumnGroups,
      eleven,thirteen,twoone,twotwo,threone,threetwo,fourtwo,small,five,six,groups,ray]
  have seven : l+s≠7 := by omega
  have eight : l+s≠8 := by omega
  simp [seven,eight]

theorem centralThreefoldLayerWeight (left : Bool) (l s : ℕ) (lp : 0 < l) (sp : 0 < s)
    (k : WindowTimeOrder l s) :
    (k.val:ℝ)*(1-centralThreefoldTilt left l s) +
      (centralThreefoldSpatialOrder (l-2*k.val) (s-k.val):ℝ)*laterWindowGridWidth (centralWindowRow left) ≤
      centralThreefoldContact left l s := by
  have kk : k.val < min (l/2) s+1 := k.isLt
  by_cases large : (if left then 9 else 7) ≤ l+s
  · let w := laterWindowGridWidth (centralWindowRow left)
    have wlo : (2/15:ℝ) ≤ w := by cases left <;> norm_num [w,centralWindowRow,laterWindowGridWidth]
    obtain ⟨_,tilt,contact,_⟩ := centralThreefoldLargeParameters left l s sp large
    have rest := centralThreefoldSpatialOrder_le (l-2*k.val) (s-k.val)
    have degree : 2*centralThreefoldSpatialOrder (l-2*k.val) (s-k.val)+15*k.val ≤ 5*(l+s) := by omega
    have degree' : 2*(centralThreefoldSpatialOrder (l-2*k.val) (s-k.val):ℝ)+15*(k.val:ℝ) ≤ 5*((l:ℝ)+s) := by
      exact_mod_cast degree
    rw [tilt,contact]
    change (k.val:ℝ)*(1-0)+(centralThreefoldSpatialOrder (l-2*k.val) (s-k.val):ℝ)*w ≤ _
    nlinarith only [mul_nonneg (show 0 ≤ 15*w-2 by linarith) (Nat.cast_nonneg (α := ℝ) k.val),
      mul_nonneg (show 0 ≤ 5*((l:ℝ)+s) - (2*↑(centralThreefoldSpatialOrder (l-2*k.val) (s-k.val))+15*↑k.val)
        by linarith only [degree']) (show 0 ≤ w by linarith)]
  · have small : l+s ≤ 8 := by cases left <;> simp at large <;> omega
    cases left <;> simp at large
    all_goals
      have lh : l ≤ 8 := by omega
      have sh : s ≤ 8 := by omega
      interval_cases l <;> interval_cases s <;> try (exfalso; omega)
      all_goals fin_cases k <;>
        norm_num [centralThreefoldTilt,centralThreefoldContact,centralThreefoldSpatialOrder,
          rightLinearSliceDegree,centralWindowRow,laterWindowGridWidth,min_def,max_def]

theorem centralThreefoldTiltBounds (left : Bool) (l s : ℕ) :
    0 ≤ centralThreefoldTilt left l s ∧ centralThreefoldTilt left l s < 1 := by
  unfold centralThreefoldTilt
  cases left <;> split_ifs <;> norm_num [centralWindowRow,laterWindowGridWidth]

theorem centralThreefoldContact_pos (left : Bool) (l s : ℕ) (lp : 0 < l) (sp : 0 < s) :
    0 < centralThreefoldContact left l s := by
  unfold centralThreefoldContact
  cases left <;> split_ifs <;> norm_num [centralWindowRow,laterWindowGridWidth] <;> positivity

private def centralThreefoldLowerRoots (left : Bool) (l s : ℕ) : ℝ × ℝ :=
  if l=1 ∧ s=1 then (3.53,1.29)
  else if l=2 ∧ s=1 then (5.14,1)
  else if l=1 ∧ s=2 then (4.101,1.095)
  else if l=1 ∧ s=3 then if left then (4.546,0.979) else (5.677,0.983)
  else if l=2 ∧ s=2 then if left then (4.447,0.949) else (5.667,0.949)
  else if l=3 ∧ s=1 then (5.656,0.936)
  else if left=true ∧ l=3 ∧ s=2 then (6.100,0.873)
  else if left=true ∧ l=4 ∧ s=2 then (6.479,0.793)
  else if l+s=5 then if left then (6.082,0.900) else (6.082,0.883)
  else if l+s=6 then if left then (6.463,0.828) else (6.463,0.7808)
  else if l+s=7 then if min l s=3 then (6.82562,0.74361) else (6.804,0.759)
  else (7.113,0.702)

set_option maxHeartbeats 3000000 in
private theorem centralThreefoldFinitePowers (left : Bool) (l s : ℕ) (lp : 0 < l) (sp : 0 < s)
    (small : l+s < (if left then 9 else 7)) :
    let r := centralWindowRow left
    let p := centralThreefoldRay left l s
    let t : ℝ := (p.2:ℝ)/p.1
    let V := pairedVolume 3 l s 1 t
    let ξ := centralThreefoldTilt left l s
    let D := centralThreefoldContact left l s
    let v := (centralThreefoldLowerRoots left l s).1
    let q := (centralThreefoldLowerRoots left l s).2
    let g : ℝ := if centralThreefoldColumnGroups l s=1 then 1 else 1.25
    0 < v ∧ 0 ≤ q ∧ 0 ≤ g ∧ 1/2 ≤ t ∧ v^3 ≤ V ∧ q^3*D ≤ 1-ξ ∧
      g^3 ≤ (centralThreefoldColumnGroups l s:ℝ) ∧
      (4/3)*(laterPairedHeight r t-ξ*((l*(2*t^3+3/2*t^2)+s*(3*t^2+t))/V)) <
        (laterThreefoldCutoff r*g+laterWindowGridWidth r*q)*v := by
  have total : l+s ≤ 8 := by cases left <;> simp at small <;> omega
  cases left <;> simp at small
  all_goals
    have lh : l ≤ 8 := by omega
    have sh : s ≤ 8 := by omega
    interval_cases l <;> interval_cases s <;> try (exfalso; omega)
    all_goals
      norm_num [centralThreefoldLowerRoots,centralThreefoldColumnGroups,centralThreefoldRay,
        centralThreefoldTilt,centralThreefoldContact,centralWindowRow,laterWindowGridWidth,
        laterPairedHeight,laterWindowLower,pairedVolume,laterThreefoldCutoff,min_def,max_def]

/-- The interpolated rows satisfy the central-window determinant comparison,
including the field-degree saving in the nonbirational cases. -/
theorem centralThreefoldThreshold (left : Bool) (l s : ℕ) (lp : 0 < l) (sp : 0 < s) :
    let r := centralWindowRow left
    let p := centralThreefoldRay left l s
    let t : ℝ := (p.2:ℝ)/p.1
    jointThreshold 3 (pairedVolume 3 l s 1 t) (laterPairedHeight r t)
      (centralThreefoldTilt left l s) (filtrationMean (pairedVolume 3 l s) t)
      (laterWindowGridWidth r) (centralThreefoldContact left l s) /
        (centralThreefoldColumnGroups l s:ℝ)^(1/3:ℝ) < laterThreefoldCutoff r := by
  intro r p t
  let w := laterWindowGridWidth r
  let D := centralThreefoldContact left l s
  let ξ := centralThreefoldTilt left l s
  let V := pairedVolume 3 l s 1 t
  let ρ := laterThreefoldCutoff r
  let h := laterPairedHeight r t
  have w0 : 0 ≤ w := by cases left <;> norm_num [w,r,centralWindowRow,laterWindowGridWidth]
  have ρ0 : 0 ≤ ρ := by cases left <;> norm_num [ρ,r,centralWindowRow,laterThreefoldCutoff]
  have Dp : 0 < D := centralThreefoldContact_pos left l s lp sp
  have ξ1 : ξ ≤ 1 := (centralThreefoldTiltBounds left l s).2.le
  have kp : 0 < (centralThreefoldColumnGroups l s:ℝ) := by
    unfold centralThreefoldColumnGroups
    split <;> norm_num
  by_cases small : l+s < (if left then 9 else 7)
  · let v := (centralThreefoldLowerRoots left l s).1
    let q := (centralThreefoldLowerRoots left l s).2
    let g : ℝ := if centralThreefoldColumnGroups l s=1 then 1 else 1.25
    obtain ⟨vp,q0,g0,ht,vol,save,groups,margin⟩ := centralThreefoldFinitePowers left l s lp sp small
    have mean := (pairedWindowFiltrationMeans l s t ht).2
    rw [mean]
    exact windowThresholdFromPowers 3 V h ξ _ w D _ ρ _ v q g (by decide)
      ((pow_pos vp 3).trans_le vol) Dp kp ξ1 w0 ρ0 vp.le q0 g0 vol save groups le_rfl
      (by
        change (1+1/(3:ℝ)) * (h - ξ * _) < (ρ*g+w*q)*v
        rw [show (1+1/(3:ℝ))=4/3 by norm_num]
        exact margin)
  · have large : (if left then 9 else 7) ≤ l+s := Nat.le_of_not_gt small
    have total : 7 ≤ l+s := (show 7 ≤ (if left then 9 else 7) by cases left <;> decide).trans large
    obtain ⟨ray,eqξ,eqD,eqk⟩ := centralThreefoldLargeParameters left l s sp large
    have eqt : t=3/2 := by norm_num [t,p,ray]
    have volume : 45*((l:ℝ)+s) ≤ V := by
      simp only [V,eqt,pairedVolume,show (3:ℕ) ≠ 2 by decide,ite_false]
      norm_num
      linarith only [Nat.cast_nonneg (α := ℝ) s]
    have Vp : 0 < V := by
      have : 0 < (l:ℝ)+s := by exact_mod_cast (show 0 < l+s by omega)
      linarith only [this,volume]
    change jointThreshold 3 V h ξ _ w D / _ < ρ
    rw [show ξ=0 from eqξ,eqk,Nat.cast_one,Real.one_rpow,div_one]
    have test (v q : ℝ) (v0 : 0 ≤ v) (q0 : 0 ≤ q) (vol : v^3 ≤ V)
        (ratio : q^3*((5/2)*w) ≤ 45) (margin : (4/3)*h < ρ*v+w*q) :
        jointThreshold 3 V h 0 (filtrationMean (pairedVolume 3 l s) t) w D < ρ :=
      untiltedWindowThresholdFromPowers 3 V h _ w D ρ h v q (by decide) Vp Dp w0 ρ0 v0 q0 vol
        (by
          rw [show D=((5/2)*w)*((l:ℝ)+s) from eqD,← mul_assoc]
          exact (mul_le_mul_of_nonneg_right ratio (by positivity)).trans volume)
        le_rfl (by convert margin using 1; norm_num)
    cases left
    · apply test 6.804 4.93 (by norm_num) (by norm_num)
      · have n : (7:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast total
        linarith only [n,volume]
      · norm_num [w,r,centralWindowRow,laterWindowGridWidth]
      · norm_num [h,eqt,ρ,w,r,centralWindowRow,laterThreefoldCutoff,laterWindowGridWidth,
          laterPairedHeight,laterWindowLower]
    · apply test 7.398 4.90 (by norm_num) (by norm_num)
      · have n : (9:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast large
        linarith only [n,volume]
      · norm_num [w,r,centralWindowRow,laterWindowGridWidth]
      · norm_num [h,eqt,ρ,w,r,centralWindowRow,laterThreefoldCutoff,laterWindowGridWidth,
          laterPairedHeight,laterWindowLower]

/-- The birational bilinear and quadratic rows use
the sharper contact on the same central grids. -/
theorem centralThreefoldBirationalThreshold (left : Bool) :
    let r := centralWindowRow left
    let w := laterWindowGridWidth r
    let ρ := laterThreefoldCutoff r
    jointThreshold 3 (pairedVolume 3 1 1 1 1) (laterPairedHeight r 1) 0
        (filtrationMean (pairedVolume 3 1 1) 1) w w < ρ ∧
      jointThreshold 3 (pairedVolume 3 2 1 1 (3/2)) (laterPairedHeight r (3/2)) (1-4*w)
        (filtrationMean (pairedVolume 3 2 1) (3/2)) w (max (4*w) (1-(1-4*w))) < ρ := by
  intro r w ρ
  constructor
  · apply untiltedWindowThresholdFromPowers 3 _ _ _ _ _ _ (laterPairedHeight r 1) 3.53 6.60
      (by decide) (by norm_num [pairedVolume])
    all_goals cases left <;>
      norm_num [w,ρ,r,centralWindowRow,laterWindowGridWidth,laterThreefoldCutoff,pairedVolume,
        laterPairedHeight,laterWindowLower]
  · rw [(pairedWindowFiltrationMeans 2 1 (3/2) (by norm_num)).2,sub_sub_cancel,max_self]
    have h := windowThresholdFromPowers 3 (pairedVolume 3 2 1 1 (3/2)) (laterPairedHeight r (3/2))
      (1-4*w) ((2*(2*(3/2:ℝ)^3+3/2*(3/2:ℝ)^2)+1*(3*(3/2:ℝ)^2+3/2))/pairedVolume 3 2 1 1 (3/2))
      w (4*w) 1 ρ _ 5.14 1 1 (by decide) (by norm_num [pairedVolume])
      (by cases left <;> norm_num [w,r,centralWindowRow,laterWindowGridWidth])
      (by norm_num) (by cases left <;> norm_num [w,r,centralWindowRow,laterWindowGridWidth])
      (by cases left <;> norm_num [w,r,centralWindowRow,laterWindowGridWidth])
      (by cases left <;> norm_num [ρ,r,centralWindowRow,laterThreefoldCutoff])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairedVolume])
      (by ring_nf; rfl) (by norm_num) le_rfl
      (by cases left <;> norm_num [ρ,w,r,centralWindowRow,laterWindowGridWidth,laterThreefoldCutoff,
        pairedVolume,laterPairedHeight,laterWindowLower])
    simpa only [Real.one_rpow,div_one,Nat.cast_ofNat,Nat.cast_one] using h

end
end SquareFreeQuintic
