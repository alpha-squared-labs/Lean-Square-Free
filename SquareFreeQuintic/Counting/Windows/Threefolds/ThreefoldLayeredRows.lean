/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLimit
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.RightQuadraticInterpolation
public import SquareFreeQuintic.Counting.Windows.Threefolds.QuarticWindowBudget
import all SquareFreeQuintic.Determinant.Taylor.Interpolation.BoundaryInterpolation

/-! The mixed and higher-degree finite rows. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- A finite row records the image bidegree, residual spatial orders,
time weight `z = 1 - ξ`, contact bound and good-prime threshold. -/
structure ThreefoldLayeredRow where
  leftDegree : ℕ
  rightDegree : ℕ
  spatialOrders : List ℕ
  timeWeight : ℚ
  contactBound : ℚ
  primeExponent : ℚ

/-- The rows at `t = 1/2`. On the upper side of the middle interval
three rows use time weight `6w` and the corresponding smaller contact. -/
def threefoldLayeredRow (upper : Bool) (i : Fin 12) : ThreefoldLayeredRow :=
  let w : ℚ := 3121/20000
  let adjusted l s orders low high : ThreefoldLayeredRow :=
    ⟨l,s,orders,if upper then 6*w else 1,if upper then high else low,if upper then 652/10000 else 6725/100000⟩
  let row l s orders z d : ThreefoldLayeredRow := ⟨l,s,orders,z,d,652/10000⟩
  ![adjusted 2 2 [7,1] (1+w) (7*w), row 2 3 [9,2] 1 (9*w),
    adjusted 3 2 [9,3] (1+3*w) (9*w), adjusted 5 1 [9,3] (1+3*w) (9*w),
    row 6 1 [11,4] 1 (11*w), row 4 2 [10,5,0] (5*w) (10*w),
    row 5 2 [12,6,1] (11*w/2) (12*w), row 6 2 [14,8,2] (6*w) (14*w),
    row 3 3 [11,5] 1 (1+5*w), row 2 4 [11,3] 1 (11*w),
    row 1 5 [11] 1 (11*w), row 4 3 [13,7,1] (3/4) (16*w)] i

/-- Residual orders for on each finite row, including the order-12
and order-14 right-quadratic boundary interpolations. -/
theorem threefoldLayeredRowInterpolation (upper : Bool) (i : Fin 12) :
    let r := threefoldLayeredRow upper i
    ∀ k : WindowTimeOrder r.leftDegree r.rightDegree,
      Interpolates 4 (r.leftDegree-2*k.val) (r.rightDegree-k.val) (r.spatialOrders[k.val]?.getD 0) := by
  dsimp only
  intro k
  cases upper <;> fin_cases i <;> fin_cases k
  all_goals first
    | exact rightQuadraticSliceInterpolation 4 _ (by decide)
    | exact rightLinearSliceInterpolation 4 _
    | exact (pureBoundaryUpper 4 _ 0).1
    | exact (pureBoundaryUpper 4 0 _).2
    | exact (singleBoundaryUpper 4 1 _).1
    | exact interpolationTable (2,3,9) (by decide)
    | exact interpolationTable (3,3,11) (by decide)
    | exact interpolationTable (2,4,11) (by decide)
    | exact table_fit 4 (by decide) 4 3 (by decide) (by decide)

private def radicalBounds (upper : Bool) (i : Fin 12) : ℚ × ℚ :=
  ![((3107:ℚ)/1000,if upper then 949/1000 else 952/1000), (3419/1000,892/1000),
    (3271/1000,if upper then 873/1000 else 879/1000), (3271/1000,if upper then 873/1000 else 879/1000),
    (3419/1000,835/1000), (3419/1000,793/1000), (3556/1000,771/1000), (3684/1000,753/1000),
    (3556/1000,825/1000), (3684/1000,835/1000), (3802/1000,835/1000), (3684/1000,6696/10000)] i

set_option maxRecDepth 10000 in
private theorem rationalMargins : ∀ upper i,
    let r := threefoldLayeredRow upper i
    let (v,q) := radicalBounds upper i
    0<r.timeWeight ∧ r.timeWeight≤1 ∧ 0<r.contactBound ∧ 0≤r.primeExponent ∧ 0<v ∧ 0≤q ∧
    v^3 ≤ 5*((r.leftDegree:ℚ)+2*r.rightDegree) ∧ q^3*r.contactBound≤r.timeWeight ∧
    (4/3:ℚ)*(1/2+1/50000-(1-r.timeWeight)/8) < (r.primeExponent+3121/20000*q)*v := by
  decide +kernel

/-- The time and contact weights are positive, and applies at
the advertised contact bound for every surviving layer. -/
theorem threefoldLayeredRowContactWeights (upper : Bool) (i : Fin 12) :
    let r := threefoldLayeredRow upper i
    0<(r.timeWeight:ℝ) ∧ (r.timeWeight:ℝ)≤1 ∧ 0<(r.contactBound:ℝ) ∧
    ∀ k : WindowTimeOrder r.leftDegree r.rightDegree,
      (k.val:ℝ)*r.timeWeight+(r.spatialOrders[k.val]?.getD 0:ℝ)*0.15605 ≤ r.contactBound := by
  dsimp only
  obtain ⟨zt,z1,d0,_⟩ := rationalMargins upper i
  refine ⟨by exact_mod_cast zt,by exact_mod_cast z1,by exact_mod_cast d0,?_⟩
  intro k
  cases upper <;> fin_cases i <;> fin_cases k <;> norm_num [threefoldLayeredRow]

/-- The exact rational comparisons imply the strict budget for the
volume and the filtration mean of the actual paired equation. -/
theorem threefoldLayeredRowBudget (upper : Bool) (i : Fin 12) (h : ℝ) (cost : h≤1/2+1/50000) :
    let r := threefoldLayeredRow upper i
    let V := pairedVolume 3 r.leftDegree r.rightDegree
    jointThreshold 3 (V 1 (1/2)) h (1-r.timeWeight) (filtrationMean V (1/2))
      0.15605 r.contactBound < r.primeExponent := by
  intro r V
  let v : ℝ := (radicalBounds upper i).1
  let q : ℝ := (radicalBounds upper i).2
  obtain ⟨zt,z1,d0,p0,v0,q0,Vpow,Qpow,strict⟩ := rationalMargins upper i
  have vp : 0<v := by dsimp only [v]; exact_mod_cast v0
  have qp : 0≤q := by dsimp only [q]; exact_mod_cast q0
  have eqV : V 1 (1/2) = 5*((r.leftDegree:ℝ)+2*r.rightDegree) := by
    dsimp [V]; norm_num [pairedVolume]; ring
  have volume : v^3≤V 1 (1/2) := by rw [eqV]; dsimp only [v]; exact_mod_cast Vpow
  have positive := (pow_pos vp 3).trans_le volume
  have mean : filtrationMean V (1/2)=1/8 := by
    norm_num [V] at ⊢
    have value := pairedFiltrationHalf 3 r.leftDegree r.rightDegree (Or.inr rfl) positive
    norm_num at value
    exact value
  rw [mean]
  have saving : q^3*(r.contactBound:ℝ)≤1-(1-(r.timeWeight:ℝ)) := by
    rw [sub_sub_cancel]
    dsimp only [q]
    exact_mod_cast Qpow
  have margin : (1+1/(3:ℝ))*(1/2+1/50000-(1-(r.timeWeight:ℝ))/8) <
      ((r.primeExponent:ℝ)*1+0.15605*q)*v := by
    have lift : (4/3:ℝ)*(1/2+1/50000-(1-(r.timeWeight:ℝ))/8) <
        ((r.primeExponent:ℝ)+3121/20000*q)*v := by
      have lifted := (Rat.cast_lt (K := ℝ)).mpr strict
      push_cast at lifted
      exact lifted
    convert lift using 1 <;> ring
  have z0 : 0<(r.timeWeight:ℝ) := by exact_mod_cast zt
  have inequality := windowThresholdFromPowers 3 (V 1 (1/2)) h (1-r.timeWeight) (1/8) 0.15605
    r.contactBound 1 r.primeExponent (1/2+1/50000-(1-(r.timeWeight:ℝ))/8) v q 1
    (by decide) positive (by exact_mod_cast d0) zero_lt_one (by linarith only [z0]) (by norm_num)
    (by exact_mod_cast p0) vp.le qp zero_le_one volume saving (by norm_num)
    (by linarith only [cost]) margin
  simpa only [Real.one_rpow,div_one] using inequality

end
end SquareFreeQuintic
