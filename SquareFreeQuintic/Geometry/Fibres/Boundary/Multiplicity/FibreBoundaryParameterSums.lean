/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVariablePowers
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Summing the colengths in boundary dimensions one and two. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Asymptotics
open scoped Topology
noncomputable section

/-- Summing the first n colengths raises the boundary dimension by one
and divides the leading coefficient by the new dimension. -/
theorem fibreBoundaryParameterSumLimit (x : ℕ → ℝ) (r : ℕ) (dim : r=1 ∨ r=2) (a : ℝ)
    (lim : Tendsto (fun k : ℕ => x k/(k:ℝ)^r) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (∑ k : Fin n, x (n-k.val))/(n:ℝ)^(r+1))
      atTop (𝓝 (a/(r+1:ℕ))) := by
  let w (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)^(r+1)-(k:ℝ)^(r+1)
  let W (n : ℕ) : ℝ := (n:ℝ)^(r+1)
  have positive (k : ℕ) : 0 < w k := by
    apply sub_pos.mpr
    apply pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self k) (by positivity) (by omega)
  have total (n : ℕ) : ∑ k ∈ range n, w k = W n := by
    simpa [w,W] using sum_range_sub W n
  have unbounded : Tendsto W atTop atTop :=
    (tendsto_pow_atTop (by omega : r+1 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have shift : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have inv : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp shift
  have scale : Tendsto (fun k : ℕ => w k/((k+1:ℕ):ℝ)^r) atTop (𝓝 ((r+1:ℕ):ℝ)) := by
    rcases dim with rfl | rfl
    · have t := tendsto_const_nhds (x := (2:ℝ)) |>.sub inv
      norm_num at t ⊢
      apply t.congr fun k => ?_
      change _ = (((k+1:ℕ):ℝ)^2-(k:ℝ)^2)/_
      push_cast; field_simp; ring
    · have t := (tendsto_const_nhds (x := (3:ℝ)) |>.sub (inv.const_mul 3)).add (inv.pow 2)
      norm_num at t ⊢
      apply t.congr fun k => ?_
      change _ = (((k+1:ℕ):ℝ)^3-(k:ℝ)^3)/_
      push_cast; field_simp; ring
  let b := a/((r+1:ℕ):ℝ)
  have avg : Tendsto (fun k : ℕ => x (k+1)/w k) atTop (𝓝 b) := by
    apply ((lim.comp shift).div scale (by positivity)).congr fun k => ?_
    change x (k+1)/((k+1:ℕ):ℝ)^r / (w k/((k+1:ℕ):ℝ)^r) = _
    field_simp
  let err (k : ℕ) := x (k+1)-b*w k
  have small : err =o[atTop] w := by
    apply isLittleO_of_tendsto (fun k h => ((positive k).ne' h).elim)
    apply (tendsto_sub_nhds_zero_iff.mpr avg).congr fun k => ?_
    change x (k+1)/w k - b = (x (k+1)-b*w k)/w k
    field_simp [(positive k).ne']
  have seq := (small.sum_range (fun k => (positive k).le) (by simpa only [total] using unbounded)).tendsto_div_nhds_zero
  have reindex (n : ℕ) : (∑ k : Fin n, x (n-k.val)) = ∑ k ∈ range n, x (k+1) := by
    rw [←Fin.sum_univ_eq_sum_range,←Equiv.sum_comp Fin.revPerm (fun k : Fin n => x (k.val+1))]
    apply Fintype.sum_congr
    intro k
    congr 1
    rw [Fin.revPerm_apply,Fin.val_rev]
    omega
  apply (show Tendsto (fun n : ℕ => (∑ k ∈ range n, err k)/(∑ k ∈ range n,w k)+b) atTop (𝓝 b)
    from by simpa using seq.add_const b).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [reindex,total]
  simp only [err,sum_sub_distrib,←mul_sum,total]
  change _ = _ / W n
  have nz : W n ≠ 0 := by dsimp [W]; positivity
  field_simp
  ring

end
end SquareFreeQuintic
