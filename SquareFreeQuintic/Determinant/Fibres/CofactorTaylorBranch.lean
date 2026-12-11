/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorMovingMatrix
public import SquareFreeQuintic.Counting.Grids.DirectionCharts
import all SquareFreeQuintic.Counting.Grids.DirectionCharts
import Mathlib.Analysis.Analytic.Binomial

/-! The square-root branch above the cofactor direction chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix Metric
open scoped Classical Topology
noncomputable section

/-- The three unit factors in a square root of a normalized incidence ratio. -/
def cofactorTaylorRootFactor (x y z : ℂ) : ℂ :=
  (1+x)^(1/2:ℂ)*(1+y)^(-(1/2):ℂ)*(1+z)^(-(1/2):ℂ)

private theorem cofactorRootFactor_sq (x y z : ℂ) :
    cofactorTaylorRootFactor x y z ^ 2 = (1+x)*(1+y)⁻¹*(1+z)⁻¹ := by
  have positive (u : ℂ) : (u^(1/2:ℂ))^2 = u := by
    rw [← Complex.cpow_mul_nat, show (1/2:ℂ)*((2:ℕ):ℂ) = 1 by norm_num,Complex.cpow_one]
  have negative (u : ℂ) : (u^(-(1/2):ℂ))^2 = u⁻¹ := by rw [Complex.cpow_neg,inv_pow,positive]
  rw [cofactorTaylorRootFactor,mul_pow,mul_pow,positive,negative,negative]

private theorem cofactorRootFactor_near :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ x y z : ℂ,
      ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖z‖ ≤ δ → ‖cofactorTaylorRootFactor x y z-1‖ ≤ 1/4 := by
  let f (u : Fin 3 → ℂ) := cofactorTaylorRootFactor (u 0) (u 1) (u 2)
  have onePlus (a : ℂ) : ContinuousAt (fun z : ℂ => (1+z)^a) 0 :=
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasFPowerSeriesAt.continuousAt
  have hc (j : Fin 3) (a : ℂ) : ContinuousAt (fun u : Fin 3 → ℂ => (1+u j)^a) 0 :=
    (onePlus a).comp_of_eq ((continuous_apply j).continuousAt (x := (0 : Fin 3 → ℂ))) rfl
  have continuous : ContinuousAt f 0 := ((hc 0 (1/2)).mul (hc 1 (-(1/2)))).mul (hc 2 (-(1/2)))
  have origin : f 0 = 1 := by simp [f,cofactorTaylorRootFactor]
  obtain ⟨d,hd,near⟩ := Metric.continuousAt_iff.mp continuous (1/4) (by norm_num)
  let δ := min (d/2) (1/2)
  refine ⟨δ,lt_min (by positivity) (by norm_num),min_le_right ..,fun x y z hx hy hz => ?_⟩
  let u : Fin 3 → ℂ := ![x,y,z]
  have radius : ‖u‖ ≤ δ := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).2 (by
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz)
  have less : ‖u‖ < d := (radius.trans (min_le_left ..)).trans_lt (by linarith)
  have h := (near (show dist u 0 < d by simpa only [dist_zero_right] using less)).le
  rw [origin,dist_eq_norm] at h
  exact h

private theorem nearestSquareRoot (s b : ℂ) : ∃ a : ℂ,
    a^2 = s⁻¹ ∧ dist b a ≤ dist b (-a) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq s⁻¹ (by decide : 0 < 2)
  by_cases near : dist b a ≤ dist b (-a)
  · exact ⟨a,ha,near⟩
  · exact ⟨-a,by simpa only [neg_sq] using ha,by simpa only [neg_neg] using (le_of_not_ge near)⟩

private theorem sameNearRoot {a b p q : ℂ} (ha : a ≠ 0) (nearest : dist b a ≤ dist b (-a))
    (pn : dist p b ≤ ‖a‖/4) (qn : dist q a ≤ ‖a‖/4) (sq : p^2 = q^2) : p = q := by
  obtain same | opposite := sq_eq_sq_iff_eq_or_eq_neg.mp sq
  · exact same
  have nearLast : dist p (-a) ≤ ‖a‖/4 := by rwa [opposite,dist_neg_neg]
  have nearNeg : dist b (-a) ≤ ‖a‖/4+‖a‖/4 := by
    exact (dist_triangle b p (-a)).trans (add_le_add ((dist_comm b p).trans_le pn) nearLast)
  have nearFirst := (dist_comm a b).trans_le (nearest.trans nearNeg)
  have total := (dist_triangle a b (-a)).trans (add_le_add nearFirst nearNeg)
  have twice : dist a (-a) = 2*‖a‖ := by
    rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul]
    norm_num
  rw [twice] at total
  linarith [norm_pos_iff.mpr ha]

/-- The pivot direction ratio of a balanced block is one. -/
theorem balancedDirectionRatioZero {A : Matrix (Fin 5) (Fin 5) ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀)
    {x : Fin 4 → ℝ} (balanced : BalancedDirection A C₀ x) : directionRatios A (integralDirection x) 0 = 1 :=
  div_self (norm_pos_iff.mp ((one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le (balanced.conjugate 0).1))

/-- The spatial Taylor variables are differences of the actual normalized directions. -/
theorem balancedTaylorVariables_some {A : Matrix (Fin 5) (Fin 5) ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀)
    {x y : Fin 4 → ℝ} (hx : BalancedDirection A C₀ x) (hy : BalancedDirection A C₀ y) (t : ℂ) (j : Fin 4) :
    fibreTaylorVariables (directionRatios A (integralDirection y))
      (directionRatios A (integralDirection x)) 0 t (some j) =
      directionRatios A (integralDirection x) j.succ-directionRatios A (integralDirection y) j.succ := by
  simp [fibreTaylorVariables,balancedDirectionRatioZero hC hx,balancedDirectionRatioZero hC hy]

private theorem rootNormBounds (C₀ : ℝ) (hC : 1 ≤ C₀) {s a : ℂ} (sq : a^2 = s⁻¹)
    (bounds : 1/C₀^2 ≤ ‖s‖ ∧ ‖s‖ ≤ C₀^2) : 1/C₀ ≤ ‖a‖ ∧ ‖a‖ ≤ C₀ := by
  have pos : 0 < C₀ := zero_lt_one.trans_le hC
  have inv : 0 < 1/C₀^2 := by positivity
  have eq : ‖a‖^2 = ‖s‖⁻¹ := by rw [← norm_pow,sq,norm_inv]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg a) (by decide : 2 ≠ 0)).mp
    rw [eq,one_div,inv_pow]
    exact inv_anti₀ (inv.trans_le bounds.1) bounds.2
  · apply (pow_le_pow_iff_left₀ (norm_nonneg a) pos.le (by decide : 2 ≠ 0)).mp
    rw [eq]
    simpa only [one_div,inv_inv] using inv_anti₀ inv bounds.1

/-- Use the square root nearest the reference left direction at time zero.
For every sufficiently close left direction with right ratios in one common
polydisc, the same branch gives the actual ratios. -/
theorem cofactorTaylorChartBranch {A B : Matrix (Fin 5) (Fin 5) ℂ} (θ : Fin 5 → ℂ) (C₀ : ℝ)
    (hC : 1 ≤ C₀) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, ‖θ i‖*r ≤ 1/2) ∧ C₀^2*r ≤ 1/2 ∧
      ∀ base : PairedDirectionPoint A B θ C₀,
      let s := directionRatios B (integralDirection base.right)
      let b := directionRatios A (integralDirection base.left)
      ∃ a : Fin 4 → ℂ, (∀ j, ‖a j‖ ≤ C₀) ∧
        ∀ p : PairedDirectionPoint A B θ C₀,
        let x := directionRatios B (integralDirection p.right)
        let u := directionRatios A (integralDirection p.left)
        let z := fibreTaylorVariables s x 0 p.z
        (∀ v, ‖z v‖ ≤ r) → (∀ i, dist (u i) (b i) ≤ 1/(4*C₀)) →
        ∀ j : Fin 4, u j.succ = a j*cofactorTaylorRootFactor
          ((-θ j.succ)*z none) ((-θ 0)*z none) ((s j.succ)⁻¹*z (some j)) := by
  classical
  obtain ⟨δ,hd,hδ,near⟩ := cofactorRootFactor_near
  let K := 1+C₀^2+∑ i, ‖θ i‖
  have hK : 0 < K := by dsimp [K]; positivity
  have thetaBound (i) : ‖θ i‖ ≤ K := (single_le_sum (fun j _ => norm_nonneg (θ j)) (mem_univ i)).trans
    (le_add_of_nonneg_left (by positivity))
  have cofactorBound : C₀^2 ≤ K := by dsimp [K]; linarith [sum_nonneg (s := univ) (fun i _ => norm_nonneg (θ i))]
  let r := δ/K
  have rp : 0 < r := div_pos hd hK
  have scales {c : ℝ} (le : c ≤ K) : c*r ≤ δ := (mul_le_mul_of_nonneg_right le rp.le).trans_eq (by
    dsimp only [r]; field_simp)
  refine ⟨r,rp,fun i => (scales (thetaBound i)).trans hδ,(scales cofactorBound).trans hδ,?_⟩
  intro base s b
  choose a sq nearest using fun j : Fin 4 => nearestSquareRoot (s j.succ) (b j.succ)
  have sbounds (i) := balancedRatioBounds hC base.rightBalance i
  have abounds (j) := rootNormBounds C₀ hC (sq j) (sbounds j.succ)
  have snonzero (i) : s i ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 1/C₀^2).trans_le (sbounds i).1)
  have sinv (i) : ‖(s i)⁻¹‖ ≤ C₀^2 := by
    rw [norm_inv]
    simpa only [one_div,inv_inv] using inv_anti₀ (by positivity : 0 < 1/C₀^2) (sbounds i).1
  refine ⟨a,fun j => (abounds j).2,?_⟩
  intro p x u z box leftNear j
  have offset : z (some j) = x j.succ-s j.succ := by
    exact balancedTaylorVariables_some hC p.rightBalance base.rightBalance p.z j
  let g := cofactorTaylorRootFactor ((-θ j.succ)*z none) ((-θ 0)*z none) ((s j.succ)⁻¹*z (some j))
  let q := a j*g
  have tsize (i : Fin 5) : ‖(-θ i)*z none‖ ≤ δ := by
    rw [norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_left (box none) (norm_nonneg _)).trans (scales (thetaBound i))
  have vsize : ‖(s j.succ)⁻¹*z (some j)‖ ≤ δ := by
    rw [norm_mul]
    exact (mul_le_mul (sinv _) (box (some j)) (norm_nonneg _) (sq_nonneg _)).trans (scales cofactorBound)
  have gNear : ‖g-1‖ ≤ 1/4 := near _ _ _ (tsize _) (tsize _) vsize
  have qNear : dist q (a j) ≤ ‖a j‖/4 := by
    rw [dist_eq_norm,show q-a j = a j*(g-1) from by dsimp [q]; ring,norm_mul,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left gNear (norm_nonneg _)
  have pNear : dist (u j.succ) (b j.succ) ≤ ‖a j‖/4 := by
    apply (leftNear _).trans
    rw [show (1:ℝ)/(4*C₀) = (1/C₀)/4 by rw [div_div,mul_comm C₀]]
    exact div_le_div_of_nonneg_right (abounds j).1 (by norm_num)
  have space : s j.succ*(1+(s j.succ)⁻¹*z (some j)) = x j.succ := by
    rw [offset]
    calc
      _ = s j.succ + (s j.succ*(s j.succ)⁻¹)*(x j.succ-s j.succ) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (snonzero _)]; ring
  have incidence := congrFun (partnerEquations hC p).2 j.succ
  change ((1-θ j.succ*z none)/(1-θ 0*z none))/(x j.succ)^1 = (u j.succ)^2 at incidence
  have qSquare : q^2 = (u j.succ)^2 := by
    rw [←incidence]
    dsimp only [q,g]
    rw [mul_pow,sq,cofactorRootFactor_sq,pow_one,←space]
    simp only [div_eq_mul_inv,neg_mul,sub_eq_add_neg,_root_.mul_inv_rev]
    ring
  exact sameNearRoot (norm_pos_iff.mp ((by positivity : 0 < 1/C₀).trans_le (abounds j).1)) (nearest j)
    pNear qNear qSquare.symm

end
end SquareFreeQuintic
