/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.DirectionCharts

/-! Passing from an integral direction cell to the two relative coordinates
at any pivot chosen by the plane branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset
noncomputable section

/-- A single spatial box constant works for every choice of pivot and
numerator on the balanced chart, including pivots other than zero.
The center may be any balanced point in the same integral cell. -/
theorem planeRelativeGridBox (U : Matrix (Fin 5) (Fin 5) ℂ) (B : ℝ) (bound : 1 ≤ B) :
    let a := fun x => U.mulVec (integralDirection x)
    ∃ C : ℝ, 0 < C ∧ ∀ i k : Fin 5, ∀ x y : Fin 4 → ℝ,
      BalancedDirection U B x → BalancedDirection U B y →
      ∀ (M : ℕ) (X w : ℝ), 1 ≤ X → X^w ≤ (M:ℝ) → directionGridCell M x=directionGridCell M y →
      let s := a y i/a y k
      0 < ‖s‖ ∧ ‖s‖ ≤ B^2 ∧ ∃ v : ℂ, a x i/a x k=s*(1+v) ∧ ‖v‖ ≤ C*X^(-w) := by
  classical
  intro a
  have bp := zero_lt_one.trans_le bound
  have ip : 0 < 1/B := by positivity
  let U' (k : Fin 5) := U.submatrix (Equiv.swap 0 k) id
  choose L lip using fun k => directionRatiosLipschitz (U' k) 1 (1/B) ip
  let L₀ : ℝ := ∑ k,(L k:ℝ)
  have lbound (k) : (L k:ℝ) ≤ L₀ := single_le_sum (fun j _ => (L j).coe_nonneg) (mem_univ k)
  have ln : 0 ≤ L₀ := (L 0).coe_nonneg.trans (lbound 0)
  refine ⟨(1+L₀)*B^2,by positivity,?_⟩
  intro i k x y hx hy M X w one mesh same s
  let τ := Equiv.swap (0:Fin 5) k
  have entry (z) (j) : (U' k).mulVec (integralDirection z) j=a z (τ j) := rfl
  have ratio (z) : directionRatios (U' k) (integralDirection z) (τ i)=a z i/a z k := by
    simp only [directionRatios,entry,τ,Equiv.swap_apply_self,Equiv.swap_apply_left]
  have bal : BalancedDirection (U' k) B y := ⟨hy.axis,fun j => hy.conjugate (τ j)⟩
  have center := balancedRatioBounds bound bal (τ i)
  rw [ratio] at center
  have sp : 0 < ‖s‖ := (show 0 < 1/B^2 by positivity).trans_le center.1
  have norm (z) (hz : BalancedDirection U B z) : ‖integralDirection z‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    refine Fin.cases (by simp [integralDirection]) (fun t => ?_) j
    simpa [integralDirection,Real.norm_eq_abs] using hz.axis t
  have den (z) (hz : BalancedDirection U B z) : 1/B≤‖(U' k).mulVec (integralDirection z) 0‖ := by
    simpa only [entry,τ,Equiv.swap_apply_left] using hz.conjugate k |>.1
  have step := lip k _ _ (norm x hx) (den x hx) (norm y hy) (den y hy)
  have proj : dist (integralDirection x) (integralDirection y) ≤ dist x y := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro j
    refine Fin.cases (by simp [integralDirection]) (fun t => ?_) j
    simpa [integralDirection,Complex.isometry_ofReal.dist_eq] using dist_le_pi_dist x y t
  have step := step.trans (mul_le_mul_of_nonneg_left proj (L k).coe_nonneg)
  have diff := (dist_le_pi_dist (directionRatios (U' k) (integralDirection x))
    (directionRatios (U' k) (integralDirection y)) (τ i)).trans step
  rw [ratio,ratio,dist_eq_norm] at diff
  have xp := zero_lt_one.trans_le one
  have mp : 0<M := by exact_mod_cast (Real.rpow_pos_of_pos xp w).trans_le mesh
  have size : dist x y ≤ X^(-w) := (scaledCellDistance mp x y same).trans (by
    rw [one_div,Real.rpow_neg xp.le]; exact inv_anti₀ (Real.rpow_pos_of_pos xp w) mesh)
  let d := a x i/a x k-s
  have err : ‖d‖≤L₀*X^(-w) := diff.trans (mul_le_mul (lbound k) size dist_nonneg ln)
  refine ⟨sp,center.2,d/s,by dsimp [d]; field_simp [norm_pos_iff.mp sp]; ring,?_⟩
  have inv : 1/‖s‖ ≤ B^2 := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity : 0<1/B^2) center.1
  rw [norm_div,div_eq_mul_one_div]
  calc
    _ ≤ (L₀*X^(-w))*B^2 := mul_le_mul err inv (by positivity) (by positivity)
    _ ≤ ((1+L₀)*B^2)*X^(-w) := by nlinarith [mul_nonneg (sq_nonneg B) (Real.rpow_nonneg xp.le (-w))]

end
end SquareFreeQuintic
