/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowThresholdPowers
public import SquareFreeQuintic.Counting.Windows.Budgets.PairedWindowMeans

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The right side for an ordinary (3,1) paired image. -/
def cubicWindowThreshold (r : ℕ) (t ξ w h : ℝ) : ℝ :=
  let V := pairedVolume r 3 1
  jointThreshold r (V 1 t) h ξ (filtrationMean V t) w (max (6*w) (1-ξ+w))

/-- The fixed (3,1) choices. The prime product can exceed
each stated exponent, including at a positive grid layer. -/
def cubicWindowFixedRow (r : ℕ) (t ξ w h ρ : ℝ) : Prop :=
  (ξ=1/4 ∧ w=3/20 ∧ h≤(1.5001+t*2.0002)/5 ∧
    ((r=3 ∧ t=3/2 ∧ 0.059≤ρ) ∨ (r=2 ∧ t=4 ∧ 0.0995≤ρ))) ∨
  (ξ=1/4 ∧ w=19/125 ∧ h≤(1.4851+t*2.0302)/5 ∧
    ((r=3 ∧ t=3/2 ∧ 0.063975≤ρ) ∨ (r=2 ∧ t=4 ∧ 0.09999≤ρ))) ∨
  (ξ=0 ∧ w=1/8 ∧ h≤(5/3+1/1000+t*(5/3+2/1000))/5 ∧
    ((r=3 ∧ t=3/2 ∧ 0.092≤ρ) ∨ (r=2 ∧ t=4 ∧ 0.098≤ρ)))

private theorem margin (r : ℕ) (t ξ w h ρ cap γ v q : ℝ) (height : h ≤ cap)
    (mean : filtrationMean (pairedVolume r 3 1) t = γ)
    (test : 0 < r ∧ 0 < w ∧ 0 ≤ ρ ∧ ξ ≤ 1 ∧ 0 < v ∧ 0 ≤ q ∧
      v^r ≤ pairedVolume r 3 1 1 t ∧ q^r*max (6*w) (1-ξ+w) ≤ 1-ξ ∧
      (1+1/(r:ℝ))*(cap-ξ*γ) < (ρ+w*q)*v) : cubicWindowThreshold r t ξ w h < ρ := by
  obtain ⟨rp,wp,ρp,ξ₁,vp,qp,volume,saving,strict⟩ := test
  have Dp := (mul_pos (by norm_num : (0:ℝ)<6) wp).trans_le (le_max_left (6*w) (1-ξ+w))
  have bound := windowThresholdFromPowers r (pairedVolume r 3 1 1 t) h ξ γ w _ 1 ρ (cap-ξ*γ) v q 1
    rp ((pow_pos vp r).trans_le volume) Dp zero_lt_one ξ₁ wp.le ρp vp.le qp zero_le_one volume saving
    (by simp) (by linarith) (by simpa using strict)
  simpa [cubicWindowThreshold,mean] using bound

/-- All six fixed central and right-window budgets with the actual
paired volume, filtration mean and possible time layer. -/
theorem cubicWindowFixedBudget {r : ℕ} {t ξ w h ρ : ℝ} (row : cubicWindowFixedRow r t ξ w h ρ) :
    cubicWindowThreshold r t ξ w h < ρ := by
  have m₂ : filtrationMean (pairedVolume 2 3 1) 4 = 52/137 := by
    rw [(pairedWindowFiltrationMeans 3 1 4 (by norm_num)).1]; norm_num [pairedVolume]
  have m₃ : filtrationMean (pairedVolume 3 3 1) (3/2) = 309/1448 := by
    rw [(pairedWindowFiltrationMeans 3 1 (3/2) (by norm_num)).2]; norm_num [pairedVolume]
  rcases row with ⟨rfl,rfl,cost,rows⟩ | ⟨rfl,rfl,cost,rows⟩ | ⟨rfl,rfl,cost,rows⟩ <;>
    rcases rows with ⟨rfl,rfl,budget⟩ | ⟨rfl,rfl,budget⟩ <;> apply lt_of_lt_of_le _ budget
  · exact margin _ _ _ _ _ _ _ _ (5656/1000) (941/1000) cost m₃ (by norm_num [pairedVolume])
  · exact margin _ _ _ _ _ _ _ _ (117/10) (91/100) cost m₂ (by norm_num [pairedVolume])
  · exact margin _ _ _ _ _ _ _ _ (113/20) (93/100) cost m₃ (by norm_num [pairedVolume])
  · exact margin _ _ _ _ _ _ _ _ (117/10) (9/10) cost m₂ (by norm_num [pairedVolume])
  · exact margin _ _ _ _ _ _ _ _ (113/20) (96/100) cost m₃ (by norm_num [pairedVolume])
  · exact margin _ _ _ _ _ _ _ _ (117/10) (94/100) cost m₂ (by norm_num [pairedVolume])

/-- B₃⋆ after combining the two (3,1) rays with the remaining rows. -/
def lowThreefoldExponent (η : ℝ) : ℝ :=
  max 0.06825 (min 0.06865 (0.06831+0.017*max (1.245-η) 0-0.016*max (η-1.245) 0))

/-- The two edges of the (3,1) comparison,
including the slopes on both sides of η=1.245. -/
theorem cubicWindowLowBudgets (η : ℝ) :
    let w : ℝ := 0.15605
    let H := fun t : ℝ => (η+t*(5-2*η))/5
    cubicWindowThreshold 3 (1/2) (1-5*w) w (H (1/2)) < 0.06865 ∧
    cubicWindowThreshold 3 (3/5) (1-5*w) w (H (3/5)) <
      0.06831+0.017*max (1.245-η) 0-0.016*max (η-1.245) 0 := by
  intro w H
  have m₀ := (pairedWindowFiltrationMeans 3 1 (1/2) (by norm_num)).2
  have m₁ := (pairedWindowFiltrationMeans 3 1 (3/5) (by norm_num)).2
  have first : cubicWindowThreshold 3 (1/2) (1-5*w) w (H (1/2)) < 0.06865 := by
    exact margin _ _ _ _ _ _ (1/2) _ (2924/1000) (94103/100000) (by dsimp [H]; linarith)
      (by rw [m₀]) (by norm_num [pairedVolume,w])
  let h₀ : ℝ := (1.245+3/5*(5-2*1.245))/5
  have anchor : cubicWindowThreshold 3 (3/5) (1-5*w) w h₀ < 0.06831 :=
    margin _ _ _ _ _ _ h₀ _ (322275/100000) (94103/100000) le_rfl (by rw [m₁]) (by norm_num [pairedVolume,w,h₀])
  let V := pairedVolume 3 3 1 1 (3/5)
  let root := V^(1/(3:ℝ))
  let slope := (4/75)/root
  have vp : 0 < V := by norm_num [V,pairedVolume]
  have rp : 0 < root := Real.rpow_pos_of_pos vp _
  have lb : 16/5 < root := by
    rw [show root = V^(3:ℝ)⁻¹ by simp only [root,one_div],Real.lt_rpow_inv_iff_of_pos (by norm_num) vp.le (by norm_num)]
    norm_num [V,pairedVolume]
  have ub : root < 13/4 := by
    rw [show root = V^(3:ℝ)⁻¹ by simp only [root,one_div],Real.rpow_inv_lt_iff_of_pos vp.le (by norm_num) (by norm_num)]
    norm_num [V,pairedVolume]
  have slo : 0.016 ≤ slope := (le_div_iff₀ rp).mpr (by linarith)
  have shi : slope ≤ 0.017 := (div_le_iff₀ rp).mpr (by linarith)
  have aff : cubicWindowThreshold 3 (3/5) (1-5*w) w (H (3/5)) =
      cubicWindowThreshold 3 (3/5) (1-5*w) w h₀ + slope*(1.245-η) := by
    simp only [cubicWindowThreshold,jointThreshold,Nat.cast_ofNat,H,h₀,slope,root,V]
    ring
  refine ⟨first,?_⟩
  rw [aff]
  rcases le_total η 1.245 with le | ge
  · rw [max_eq_left (by linarith),max_eq_right (by linarith),mul_zero,sub_zero]
    linarith [mul_le_mul_of_nonneg_right shi (sub_nonneg.mpr le)]
  · rw [max_eq_right (by linarith),max_eq_left (by linarith),mul_zero,add_zero]
    linarith [mul_le_mul_of_nonneg_right slo (sub_nonneg.mpr ge)]

end
end SquareFreeQuintic
