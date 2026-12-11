/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.FourfoldContact
public import SquareFreeQuintic.Geometry.Cones.Sections.FourfoldVolume
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLargeBudget

/-! The strict four-dimensional comparison on the half ray. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem fourfoldHalfComparison (V D γ v q : ℝ)
    (Vp : 0 < V) (Dp : 0 < D) (v0 : 0 ≤ v) (q0 : 0 ≤ q)
    (volume : v^4 ≤ V) (ratio : q^4*D ≤ V) (margin : (5/8:ℝ) < 0.061*v+0.15605*q) :
    jointThreshold 4 V (1/2) 0 γ 0.15605 D < 0.061 := by
  apply untiltedWindowThresholdFromPowers 4 V (1/2) γ 0.15605 D 0.061 (1/2) v q
    (by decide) Vp Dp (by norm_num) (by norm_num) v0 q0 volume ratio le_rfl
  norm_num at margin ⊢
  exact margin

/-- The shift in the right degree enters both radicals through x = l+2s.
The endpoint x = 5, the next point, and one constant lower bound on
the ratio cover all integral x ≥ 5. -/
private theorem fourfoldLargeHalfBudget (x : ℕ) (large : 5 ≤ x) (γ : ℝ) :
    jointThreshold 4 ((35/2)*(x:ℝ)) (1/2) 0 γ 0.15605 (2*0.15605*((x:ℝ)-1)) < 0.061 := by
  have xp : (5:ℝ) ≤ x := by exact_mod_cast large
  have Vp : (0:ℝ) < (35/2)*(x:ℝ) := by linarith
  have Dp : (0:ℝ) < 2*0.15605*((x:ℝ)-1) := by linarith
  by_cases h : 7 ≤ x
  · have x7 : (7:ℝ) ≤ x := by exact_mod_cast h
    apply fourfoldHalfComparison _ _ γ 3.3268 2.7364 Vp Dp (by norm_num) (by norm_num)
    · exact (by norm_num : (3.3268:ℝ)^4 ≤ (35/2)*7).trans (by linarith)
    · have coef : (2.7364:ℝ)^4*(2*0.15605) ≤ 35/2 := by norm_num
      calc
        _ = ((2.7364:ℝ)^4*(2*0.15605))*((x:ℝ)-1) := by ring
        _ ≤ (35/2)*((x:ℝ)-1) := mul_le_mul_of_nonneg_right coef (by linarith)
        _ ≤ _ := by linarith
    · norm_num
  have range : x=5 ∨ x=6 := by omega
  rcases range with rfl | rfl
  · exact fourfoldHalfComparison _ _ γ 3.0584 2.8934 Vp Dp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact fourfoldHalfComparison _ _ γ 3.201 2.864 Vp Dp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- Every actual fourfold bidegree, including the pure coordinate cases,
satisfies the same half-ray budget in both windows. Since ξ=0 the value
of the filtration mean is immaterial. -/
theorem fourfoldWindowThreshold (l s : ℕ) (pos : 0 < l+s) (γ : ℝ) :
    0 < fourfoldContactBound l s ∧
    jointThreshold 4 (fourfoldVolume l s 1 (1/2)) (1/2) 0 γ 0.15605 (fourfoldContactBound l s) < 0.061 := by
  have total : (1:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 1 ≤ l+s by omega)
  have right : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have Vp : (0:ℝ) < (35/2)*((l:ℝ)+2*s) := by linarith
  rw [(fourfoldVolumeSpecial l s).1]
  by_cases pure : l=0 ∨ s=0
  · rw [fourfoldContactBound,ite_eq_left pure]
    have Dp : (0:ℝ) < 0.15605*((l:ℝ)+s) := by linarith
    refine ⟨Dp,?_⟩
    apply fourfoldHalfComparison _ _ γ 2.0453 3.2541 Vp Dp (by norm_num) (by norm_num)
    · exact (by norm_num : (2.0453:ℝ)^4 ≤ 35/2).trans (by linarith)
    · have coef : (3.2541:ℝ)^4*0.15605 ≤ 35/2 := by norm_num
      calc
        _ = ((3.2541:ℝ)^4*0.15605)*((l:ℝ)+s) := by ring
        _ ≤ (35/2)*((l:ℝ)+s) := mul_le_mul_of_nonneg_right coef (by linarith)
        _ ≤ _ := by linarith
    · norm_num
  by_cases small : l+s≤3
  · have cases : (l=1 ∧ s=1) ∨ (l=2 ∧ s=1) ∨ (l=1 ∧ s=2) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨by norm_num [fourfoldContactBound],?_⟩
      exact fourfoldHalfComparison _ _ γ 2.6917 3.2541 Vp (by norm_num [fourfoldContactBound])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [fourfoldContactBound]) (by norm_num)
    · refine ⟨by norm_num [fourfoldContactBound],?_⟩
      exact fourfoldHalfComparison _ _ γ 2.8925 2.8925 Vp (by norm_num [fourfoldContactBound])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [fourfoldContactBound]) (by norm_num)
    · refine ⟨by norm_num [fourfoldContactBound],?_⟩
      exact fourfoldHalfComparison _ _ γ 3.0584 3.2541 Vp (by norm_num [fourfoldContactBound])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [fourfoldContactBound]) (by norm_num)
  · rw [fourfoldContactBound,ite_eq_right pure,ite_eq_right (show l+s≠2 by omega),ite_eq_right (show l+s≠3 by omega)]
    have large : 5 ≤ l+2*s := by omega
    have bound : (5:ℝ) ≤ (l:ℝ)+2*s := by exact_mod_cast large
    refine ⟨by linarith,?_⟩
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using fourfoldLargeHalfBudget (l+2*s) large γ

end
end SquareFreeQuintic
