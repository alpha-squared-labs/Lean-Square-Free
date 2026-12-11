/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldBudget
public import SquareFreeQuintic.Counting.Windows.Fivefolds.LaterAmbientWindowParent

/-! The fourfold rows on the (2,3) ray. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The largest weighted contact order needed on the later fourfold rows.
The mixed rows of total degree two and three retain their small-degree bounds. -/
def laterFourfoldContact (w : ℝ) (l s : ℕ) : ℝ :=
  if l=0 ∨ s=0 then w*((l:ℝ)+s)
  else if l+s=2 then 3*w
  else if l+s=3 then if l=2 then 1 else 5*w
  else 3*w*((l:ℝ)+s)

theorem laterFourfoldContact_pos (w : ℝ) (wp : 0 < w) (l s : ℕ) (pos : 0 < l+s) :
    0 < laterFourfoldContact w l s := by
  have total : 0 < (l:ℝ)+s := by exact_mod_cast pos
  unfold laterFourfoldContact
  split_ifs <;> positivity

/-- A time layer at order k has bidegree (l−2k,s−k). At the later grid
widths its time weight and spatial interpolation order fit the row bound. -/
theorem laterFourfoldLayerWeight (w : ℝ) (hw : 1/8 ≤ w) (whi : w ≤ 1/5)
    (l s : ℕ) (k : WindowTimeOrder l s) :
    (k.val:ℝ)+w*fourfoldLayerDegree l s k ≤ laterFourfoldContact w l s := by
  have kd : k.val < min (l/2) s+1 := k.isLt
  by_cases pure : l=0 ∨ s=0
  · have zero : k.val=0 := by rcases pure with h | h <;> omega
    simp [laterFourfoldContact,fourfoldLayerDegree,pure,zero,Nat.cast_add]
  by_cases small : l+s≤3
  · have rows : (l=1 ∧ s=1) ∨ (l=2 ∧ s=1) ∨ (l=1 ∧ s=2) := by omega
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have zero : k.val=0 := by omega
      norm_num [laterFourfoldContact,fourfoldLayerDegree,zero,mul_comm]
    · have layer : k.val=0 ∨ k.val=1 := by omega
      rcases layer with zero | one
      · norm_num [laterFourfoldContact,fourfoldLayerDegree,zero]
        linarith only [whi]
      · norm_num [laterFourfoldContact,fourfoldLayerDegree,one]
    · have zero : k.val=0 := by omega
      norm_num [laterFourfoldContact,fourfoldLayerDegree,zero,mul_comm]
  · let a := l-2*k.val
    let b := s-k.val
    have sum : a+b+3*k.val=l+s := by dsimp only [a,b]; omega
    have degree : fourfoldLayerDegree l s k + 8*k.val ≤ 3*(l+s) := by
      change (if a=0 ∨ b=0 then a+b else if l+s≤3 then 2*(l+s)-1
        else 2*(a+b)+2*(min a b-1)) + 8*k.val ≤ 3*(l+s)
      split_ifs with residual
      · omega
      · have minBound : 2*min a b ≤ a+b := by omega
        omega
    have scaled : (fourfoldLayerDegree l s k:ℝ)+8*(k.val:ℝ) ≤ 3*((l:ℝ)+s) := by
      exact_mod_cast degree
    rw [laterFourfoldContact,ite_eq_right pure,ite_eq_right (show l+s≠2 by omega),ite_eq_right (show l+s≠3 by omega)]
    calc
      _ ≤ w*((fourfoldLayerDegree l s k:ℝ)+8*(k.val:ℝ)) := by
        nlinarith only [mul_nonneg (show 0 ≤ 8*w-1 by linarith) (Nat.cast_nonneg (α := ℝ) k.val)]
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left scaled (show 0 ≤ w by linarith) using 1; ring

theorem fourfoldVolumeThreeHalves (l s : ℕ) :
    fourfoldVolume l s 1 (3/2) = 289.5*(l:ℝ)+307*(s:ℝ) := by
  norm_num [fourfoldVolume]
  ring

/-- The central right comparison is stronger than the cutoff used in
the common layer budget. The right endpoint retains its affine cutoff. -/
def laterFourfoldCutoff (row : LaterWindowRow) (η : ℝ) : ℝ :=
  match row with
  | .centralLeft => 0.063975
  | .centralRight => 0.064
  | .rightEndpoint => 0.077-0.100*(η-5/3)

theorem laterFourfoldCutoff_le (row : LaterWindowRow) (η j : ℝ) :
    laterFourfoldCutoff row η ≤ laterWindowExponents row η j 3 := by
  cases row
  · exact le_rfl
  · change (0.064:ℝ) ≤ 0.06516
    norm_num
  · exact le_rfl

private def referenceVolume : Fin 5 → ℝ := ![289.5,596.5,886,903.5,1158]

private def referenceContact (w : ℝ) : Fin 5 → ℝ := ![w,3*w,1,5*w,12*w]

/-- Compare the volume and the volume/contact ratio with their values
at the first pure, small mixed, or general mixed degree. -/
private theorem fourfoldReference (w : ℝ) (wp : 0 < w) (l s : ℕ) (pos : 0 < l+s) :
    ∃ i : Fin 5, referenceVolume i ≤ fourfoldVolume l s 1 (3/2) ∧
      0 < referenceContact w i ∧
      laterFourfoldContact w l s * referenceVolume i ≤ referenceContact w i * fourfoldVolume l s 1 (3/2) := by
  have total : (1:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast pos
  have sn : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  rw [fourfoldVolumeThreeHalves]
  by_cases pure : l=0 ∨ s=0
  · refine ⟨0,?_,wp,?_⟩
    · change (289.5:ℝ) ≤ _
      linarith only [total,sn]
    · rw [laterFourfoldContact,ite_eq_left pure]
      change w*((l:ℝ)+s)*289.5 ≤ w*(289.5*(l:ℝ)+307*(s:ℝ))
      nlinarith only [mul_nonneg wp.le sn]
  by_cases small : l+s≤3
  · have rows : (l=1 ∧ s=1) ∨ (l=2 ∧ s=1) ∨ (l=1 ∧ s=2) := by omega
    rcases rows with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨1,?_,?_,?_⟩
      · norm_num [referenceVolume]
      · change 0 < 3*w
        positivity
      · norm_num [referenceVolume,referenceContact,laterFourfoldContact]
    · exact ⟨2,by norm_num [referenceVolume],by norm_num [referenceContact],
        by norm_num [referenceVolume,referenceContact,laterFourfoldContact]⟩
    · refine ⟨3,?_,?_,?_⟩
      · norm_num [referenceVolume]
      · change 0 < 5*w
        positivity
      · norm_num [referenceVolume,referenceContact,laterFourfoldContact]
  · have large : (4:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 4 ≤ l+s by omega)
    refine ⟨4,?_,?_,?_⟩
    · change (1158:ℝ) ≤ _
      linarith only [large,sn]
    · change 0 < 12*w
      positivity
    · rw [laterFourfoldContact,ite_eq_right pure,ite_eq_right (show l+s≠2 by omega),ite_eq_right (show l+s≠3 by omega)]
      change 3*w*((l:ℝ)+s)*1158 ≤ 12*w*(289.5*(l:ℝ)+307*(s:ℝ))
      nlinarith only [mul_nonneg wp.le sn]

private def referenceRoots (row : LaterWindowRow) (i : Fin 5) : ℝ × ℝ :=
  ![(4.12,6.60),(4.94,6.01),(5.45,5.45),(5.48,5.87),
    (5.83,if row=.rightEndpoint then 5.27 else 5.019)] i

private def paddedFourfoldNumerator (row : LaterWindowRow) (η : ℝ) : ℝ :=
  match row with
  | .centralLeft => 1.4851+(3/2)*2.0302
  | .centralRight => 1.5001+(3/2)*2.0002
  | .rightEndpoint => (5/3+1/1000)+(3/2)*(5/3)-2*(η-5/3)

private theorem referencePowers (row : LaterWindowRow) (i : Fin 5) :
    let (v,q) := referenceRoots row i
    0 ≤ v ∧ 0 ≤ q ∧ v^4 ≤ referenceVolume i ∧
      q^4*referenceContact (laterWindowGridWidth row) i ≤ referenceVolume i := by
  cases row <;> fin_cases i <;> norm_num [referenceRoots,referenceVolume,referenceContact,laterWindowGridWidth]

private theorem referenceMargin (row : LaterWindowRow) (η : ℝ) (mem : η ∈ laterWindowInterval row)
    (i : Fin 5) :
    let (v,q) := referenceRoots row i
    paddedFourfoldNumerator row η / 4 < laterFourfoldCutoff row η * v + laterWindowGridWidth row * q := by
  cases row
  · fin_cases i <;> norm_num [referenceRoots,paddedFourfoldNumerator,laterFourfoldCutoff,laterWindowGridWidth]
  · fin_cases i <;> norm_num [referenceRoots,paddedFourfoldNumerator,laterFourfoldCutoff,laterWindowGridWidth]
  · have lo : (5:ℝ)/3 ≤ η := mem.1
    have hi : η ≤ (2.10:ℝ) := mem.2
    fin_cases i <;> norm_num [referenceRoots,paddedFourfoldNumerator,laterFourfoldCutoff,laterWindowGridWidth] <;>
      linarith only [lo,hi]

/-- The pure, small mixed and general mixed rows satisfy the strict
fourfold comparison at the two original heights. On the right the
affine comparison holds all the way from 5/3 to 2.10. -/
theorem laterFourfoldThreshold (row : LaterWindowRow) (η : ℝ) (mem : η ∈ laterWindowInterval row)
    (l s : ℕ) (pos : 0 < l+s) (γ : ℝ) :
    jointThreshold 4 (fourfoldVolume l s 1 (3/2)) ((η+(3/2)*(5-2*η))/5)
      0 γ (laterWindowGridWidth row) (laterFourfoldContact (laterWindowGridWidth row) l s)
        < laterFourfoldCutoff row η := by
  let w := laterWindowGridWidth row
  let V := fourfoldVolume l s 1 (3/2)
  let D := laterFourfoldContact w l s
  have wp : 0 < w := by cases row <;> norm_num [w,laterWindowGridWidth]
  have dp : 0 < D := laterFourfoldContact_pos w wp l s pos
  have vp : 0 < V := by
    have total : 0 < (l:ℝ)+s := by exact_mod_cast pos
    dsimp only [V]
    rw [fourfoldVolumeThreeHalves]
    linarith only [total,Nat.cast_nonneg (α := ℝ) s]
  have height : (η+(3/2)*(5-2*η))/5 ≤ paddedFourfoldNumerator row η / 5 := by
    cases row
    · have lo : (1.485:ℝ) ≤ η := mem.1
      dsimp [paddedFourfoldNumerator]
      linarith only [lo]
    · have lo : (1.5:ℝ) ≤ η := mem.1
      dsimp [paddedFourfoldNumerator]
      linarith only [lo]
    · dsimp [paddedFourfoldNumerator]
      linarith
  have cutoff : 0 ≤ laterFourfoldCutoff row η := by
    cases row
    · norm_num [laterFourfoldCutoff]
    · norm_num [laterFourfoldCutoff]
    · have hi : η ≤ (2.10:ℝ) := mem.2
      dsimp [laterFourfoldCutoff]
      linarith only [hi]
  obtain ⟨i,vol,cp,cross⟩ := fourfoldReference w wp l s pos
  let v := (referenceRoots row i).1
  let q := (referenceRoots row i).2
  have powers : 0 ≤ v ∧ 0 ≤ q ∧ v^4 ≤ referenceVolume i ∧
      q^4 * referenceContact w i ≤ referenceVolume i := by
    simpa only [v,q,w,Prod.eta] using referencePowers row i
  obtain ⟨v0,q0,v4,q4⟩ := powers
  have ratio : q^4*D ≤ V := by
    apply le_of_mul_le_mul_right ?_ cp
    calc
      q^4*D*referenceContact w i = D*(q^4*referenceContact w i) := by ring
      _ ≤ D*referenceVolume i := mul_le_mul_of_nonneg_left q4 dp.le
      _ ≤ referenceContact w i*V := cross
      _ = V*referenceContact w i := mul_comm ..
  refine untiltedWindowThresholdFromPowers 4 V _ γ w D _ _ v q
    (by decide) vp dp wp.le cutoff v0 q0 (v4.trans vol) ratio height ?_
  have margin : paddedFourfoldNumerator row η / 4 < laterFourfoldCutoff row η * v + w * q := by
    simpa only [v,q,w,Prod.eta] using referenceMargin row η mem i
  linarith only [margin]

end
end SquareFreeQuintic
