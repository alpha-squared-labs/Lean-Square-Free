/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.ThreefoldLargeContact
public import SquareFreeQuintic.Determinant.DeterminantMethod

/-! The infinite threefold ranges, using rational certificates
for the two radicals in the untilted threshold. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The high bidegrees outside the finite rows. -/
def threefoldLargeBidegree (l s : ℕ) : Prop :=
  (s=1 ∧ 7 ≤ l) ∨ (2 ≤ s ∧ 9 ≤ l+s) ∨ (l+s=7 ∧ 4 ≤ s) ∨ (l+s=8 ∧ 3 ≤ s)

/-- The higher-slope choice on the upper side of the middle window. -/
def threefoldLargeUsesThreeFifths (upper : Bool) (l s : ℕ) : Bool :=
  upper && decide (s=1 ∨ 9 ≤ l+s)

/-- Original-coordinate heights including the common neighborhood padding. -/
def threefoldLargeHeightCap (long : Bool) : ℚ := if long then 54682/100000 else 50002/100000

/-- Lower- and upper-side target exponents for the prime product. -/
def threefoldLargePrimeCutoff (upper : Bool) : ℚ := if upper then 652/10000 else 6725/100000

private def volumeFactor (long : Bool) : ℚ := if long then 873/125 else 5
private def rightVolumeFactor (long : Bool) : ℚ := if long then 692/125 else 5
private def contactOffset (right : ℕ) : ℚ := if right=1 then -3 else -1
private def width : ℚ := 3121/20000

private theorem widthReal : (width:ℝ)=0.15605 := by norm_num [width]

private structure DegreeBand where
  long : Bool
  upper : Bool
  first : ℕ
  last : Option ℕ
  right : ℕ
  volumeRoot : ℚ
  ratioRoot : ℚ

private def degreeBands (i : Fin 15) : DegreeBand :=
  let band long upper first last right v q : DegreeBand := ⟨long,upper,first,last,right,v/10000,q/10000⟩
  ![band false false 8 (some 8) 1 35568 27411,
    band false false 9 (some 10) 1 36840 26953,
    band false false 11 (some 12) 1 39148 26652,
    band false false 13 none 1 41212 25209,
    band false false 9 (some 10) 2 38029 26356,
    band false false 11 (some 11) 2 40207 26260,
    band false false 12 none 2 41212 25209,
    band true true 8 (some 8) 1 39452 30404,
    band true true 9 (some 11) 1 40894 29771,
    band true true 12 none 1 44704 28179,
    band true true 9 (some 9) 2 41969 29214,
    band true true 10 (some 10) 2 43251 29119,
    band true true 11 none 2 44462 28179,
    band false true 7 (some 7) 4 38029 27471,
    band false true 8 (some 8) 3 38029 26953] i

set_option maxRecDepth 10000 in
private theorem checkedBands : ∀ i : Fin 15,
    let r := degreeBands i
    let A := volumeFactor r.long
    let K := rightVolumeFactor r.long
    let v := r.volumeRoot
    let q := r.ratioRoot
    let last := (r.last.getD r.first : ℚ)
    let c := q^3*width
    let ρ := threefoldLargePrimeCutoff r.upper
    7 ≤ r.first ∧ 0 ≤ A ∧ 0 ≤ K ∧ 0 ≤ ρ ∧ 0<v ∧ 0 ≤ q ∧
    v^3 ≤ A*r.first+K*r.right ∧ c*(2*last+r.right+contactOffset r.right) ≤ A*last+K*r.right ∧ c ≤ K ∧
    (if r.last.isSome then A ≤ 2*c else 2*c ≤ A) ∧
    (4/3:ℚ)*threefoldLargeHeightCap r.long < ρ*v+width*q := by decide +kernel

/-- The untilted form, with the real saving and the volume combined
under one radical. The second root bounds `V/D` from below. -/
theorem untiltedWindowThresholdFromPowers (r : ℕ) (V h γ w D ρ cap v q : ℝ)
    (rp : 0<r) (Vp : 0<V) (Dp : 0<D) (w0 : 0 ≤ w) (ρ0 : 0 ≤ ρ) (v0 : 0 ≤ v) (q0 : 0 ≤ q)
    (volume : v^r ≤ V) (ratio : q^r*D ≤ V) (height : h ≤ cap)
    (margin : (1+1/(r:ℝ))*cap<ρ*v+w*q) : jointThreshold r V h 0 γ w D < ρ := by
  have pos : (0:ℝ)<r := by exact_mod_cast rp
  have root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (le : x^r ≤ y) : x ≤ y^(1/(r:ℝ)) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos hx hy pos,Real.rpow_natCast]; exact le
  have vr := root v V v0 Vp.le volume
  have qr := root q (V/D) q0 (div_nonneg Vp.le Dp.le) ((le_div_iff₀ Dp).mpr ratio)
  rw [jointThreshold,zero_mul,sub_zero,sub_zero,sub_lt_iff_lt_add,div_lt_iff₀ (Real.rpow_pos_of_pos Vp _)]
  calc
    _ ≤ (1+1/(r:ℝ))*cap := mul_le_mul_of_nonneg_left height (by positivity)
    _ < ρ*v+w*q := margin
    _ ≤ ρ*V^(1/(r:ℝ))+w*(V/D)^(1/(r:ℝ)) := by gcongr
    _ = _ := by
      rw [add_mul,mul_assoc,← Real.mul_rpow (one_div_nonneg.mpr Dp.le) Vp.le]
      rw [show (1/D)*V=V/D by ring]

private theorem bandBudget (i : Fin 15) (L s : ℕ) (h γ : ℝ) :
    let r := degreeBands i
    r.first ≤ L → (∀ n, r.last=some n → L ≤ n) → r.right ≤ s →
    h ≤ (threefoldLargeHeightCap r.long:ℝ) →
    jointThreshold 3 ((volumeFactor r.long:ℝ)*L+(rightVolumeFactor r.long:ℝ)*s) h 0 γ 0.15605
      (0.15605*(2*L+s+(contactOffset r.right:ℝ))) < (threefoldLargePrimeCutoff r.upper:ℝ) := by
  intro r start stop right cost
  let A : ℝ := volumeFactor r.long
  let K : ℝ := rightVolumeFactor r.long
  let v : ℝ := r.volumeRoot
  let q : ℝ := r.ratioRoot
  let c : ℝ := q^3*(width:ℝ)
  let δ : ℝ := contactOffset r.right
  let last := r.last.getD r.first
  obtain ⟨seven,a0,k0,p0,vp,q0,hv,hq,slope,interval,strict⟩ := checkedBands i
  have startR : (r.first:ℝ) ≤ L := by exact_mod_cast start
  have rightR : (r.right:ℝ) ≤ s := by exact_mod_cast right
  have A0 : 0 ≤ A := by dsimp only [A]; exact_mod_cast a0
  have K0 : 0 ≤ K := by dsimp only [K]; exact_mod_cast k0
  have vPos : 0<v := by dsimp only [v]; exact_mod_cast vp
  have vol : v^3 ≤ A*(L:ℝ)+K*(s:ℝ) := by
    have endpoint := (Rat.cast_le (K := ℝ)).mpr hv
    push_cast at endpoint
    exact endpoint.trans (by gcongr)
  have Dpos : 0<(width:ℝ)*(2*(L:ℝ)+s+δ) := by
    have Lmin : (7:ℝ) ≤ L := by exact_mod_cast (seven.trans start)
    have δmin : (-3:ℝ) ≤ δ := by dsimp [δ,contactOffset]; split <;> norm_num
    exact mul_pos (by norm_num [widthReal]) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have fixedLast : 0 ≤ (2*c-A)*((last:ℝ)-L) := by
    cases eq : r.last with
    | none =>
      have le : 2*c ≤ A := by
        have rr : (degreeBands i).last = none := eq
        simp only [rr,Option.isSome_none] at interval
        have lifted := (Rat.cast_le (K := ℝ)).mpr interval
        push_cast at lifted
        exact lifted
      have endEq : last=r.first := by simp [last,eq]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (by rw [endEq]; exact sub_nonpos.mpr startR)
    | some n =>
      have le : A ≤ 2*c := by
        have rr : (degreeBands i).last = some n := eq
        simp only [rr,Option.isSome_some,ite_true] at interval
        have lifted := (Rat.cast_le (K := ℝ)).mpr interval
        push_cast at lifted
        exact lifted
      have endEq : last=n := by simp [last,eq]
      exact mul_nonneg (sub_nonneg.mpr le) (by rw [endEq]; exact sub_nonneg.mpr (by exact_mod_cast stop n eq))
  have fixedRight : 0 ≤ (K-c)*((s:ℝ)-r.right) := by
    apply mul_nonneg _ (sub_nonneg.mpr rightR)
    apply sub_nonneg.mpr
    have lifted := (Rat.cast_le (K := ℝ)).mpr slope
    push_cast at lifted
    exact lifted
  have ratio : q^3*((width:ℝ)*(2*(L:ℝ)+s+δ)) ≤ A*(L:ℝ)+K*(s:ℝ) := by
    have endpoint := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at endpoint
    change c*(2*(last:ℝ)+r.right+δ) ≤ A*(last:ℝ)+K*(r.right:ℝ) at endpoint
    rw [← mul_assoc]
    change c*(2*(L:ℝ)+s+δ) ≤ A*(L:ℝ)+K*(s:ℝ)
    nlinarith only [endpoint,fixedLast,fixedRight]
  have margin := (Rat.cast_lt (K := ℝ)).mpr strict
  push_cast at margin
  have result := untiltedWindowThresholdFromPowers 3 (A*(L:ℝ)+K*(s:ℝ)) h γ (width:ℝ)
    ((width:ℝ)*(2*(L:ℝ)+s+δ)) (threefoldLargePrimeCutoff r.upper:ℝ) (threefoldLargeHeightCap r.long:ℝ) v q
    (by decide) ((pow_pos vPos 3).trans_le vol) Dpos (by norm_num [widthReal])
    (by exact_mod_cast p0) vPos.le (by dsimp only [q]; exact_mod_cast q0) vol ratio cost (by convert margin using 1; ring)
  simpa only [widthReal] using result

private def selectBand (upper : Bool) (L s : ℕ) : Fin 15 :=
  if s=1 then
    if upper then (if L ≤ 8 then 7 else if L ≤ 11 then 8 else 9)
    else (if L ≤ 8 then 0 else if L ≤ 10 then 1 else if L ≤ 12 then 2 else 3)
  else if L ≤ 7 then 13 else if L ≤ 8 then 14
  else if upper then (if L ≤ 9 then 10 else if L ≤ 10 then 11 else 12)
  else (if L ≤ 10 then 4 else if L ≤ 11 then 5 else 6)

private theorem selectedBandFits (upper : Bool) (l s : ℕ) (high : threefoldLargeBidegree l s) :
    let r := degreeBands (selectBand upper (l+s) s)
    r.long=threefoldLargeUsesThreeFifths upper l s ∧ r.first ≤ l+s ∧
      (∀ n, r.last=some n → l+s ≤ n) ∧ r.right ≤ s ∧ (r.right=1 ↔ s=1) ∧
      threefoldLargePrimeCutoff r.upper ≤ threefoldLargePrimeCutoff upper := by
  dsimp only
  unfold threefoldLargeBidegree at high
  by_cases one : s=1
  · have lo : 8 ≤ l+s := by omega
    cases upper <;> simp [selectBand,threefoldLargeUsesThreeFifths,one] <;> split_ifs <;>
      norm_num [degreeBands,threefoldLargePrimeCutoff,one] <;> omega
  by_cases large : 9 ≤ l+s
  · have right : 2 ≤ s := by omega
    have seven : ¬l+s ≤ 7 := by omega
    have eight : ¬l+s ≤ 8 := by omega
    have ray : threefoldLargeUsesThreeFifths upper l s = upper := by simp [threefoldLargeUsesThreeFifths,large]
    cases upper <;> simp [selectBand,one,seven,eight,ray] <;> split_ifs <;>
      norm_num [degreeBands,threefoldLargePrimeCutoff,one] <;> omega
  have ray : threefoldLargeUsesThreeFifths upper l s = false := by simp [threefoldLargeUsesThreeFifths,one,large]
  by_cases seven : l+s ≤ 7
  · cases upper <;> norm_num [selectBand,one,seven,ray,degreeBands,threefoldLargePrimeCutoff] <;> omega
  · have eight : l+s ≤ 8 := by omega
    cases upper <;> norm_num [selectBand,one,seven,eight,ray,degreeBands,threefoldLargePrimeCutoff] <;> omega

/-- The half-ray and the three-fifths ray at the strict
prime budgets, for all bidegrees in the infinite ranges. -/
theorem threefoldLargeWindowBudget (upper : Bool) (l s : ℕ) (high : threefoldLargeBidegree l s) (h γ : ℝ) :
    let long := threefoldLargeUsesThreeFifths upper l s
    let t : ℝ := if long then 3/5 else 1/2
    h ≤ (threefoldLargeHeightCap long:ℝ) →
    jointThreshold 3 (pairedVolume 3 l s 1 t) h 0 γ 0.15605 ((threefoldLargeContactDegree l s:ℝ)*0.15605) <
      (threefoldLargePrimeCutoff upper:ℝ) := by
  intro long t height
  let i := selectBand upper (l+s) s
  let r := degreeBands i
  obtain ⟨ray,lo,hi,right,linear,cutoff⟩ := selectedBandFits upper l s high
  have sameRay : r.long=long := ray
  have sameLinear : r.right=1 ↔ s=1 := linear
  have bound := bandBudget i (l+s) s h γ lo hi right (by rwa [ray])
  have volume : pairedVolume 3 l s 1 t = (volumeFactor r.long:ℝ)*(↑(l+s):ℝ)+(rightVolumeFactor r.long:ℝ)*s := by
    rw [sameRay]
    cases hlong : long <;> norm_num [t,hlong,volumeFactor,rightVolumeFactor,pairedVolume] <;> ring
  have contact : (threefoldLargeContactDegree l s:ℝ)*0.15605 =
      0.15605*(2*(↑(l+s):ℝ)+s+(contactOffset r.right:ℝ)) := by
    by_cases one : s=1
    · have rowOne : r.right=1 := sameLinear.mpr one
      simp [threefoldLargeContactDegree,contactOffset,rowOne,one]
      ring
    · have pos : 1 ≤ 2*(l+s)+s := by unfold threefoldLargeBidegree at high; omega
      have rowOther : r.right ≠ 1 := mt sameLinear.mp one
      simp only [threefoldLargeContactDegree,ite_eq_right one,contactOffset,ite_eq_right rowOther]
      rw [Nat.cast_sub pos]
      push_cast; norm_num; ring
  rw [volume,contact]
  exact bound.trans_le (by exact_mod_cast cutoff)

end
end SquareFreeQuintic
