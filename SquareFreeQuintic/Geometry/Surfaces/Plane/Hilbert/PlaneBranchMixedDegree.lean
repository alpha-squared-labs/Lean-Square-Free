/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneBranchHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneNetHilbertBounds

/-! The mixed Hilbert coefficient of the original surface computed from the residual plane system. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial Submodule
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem netRayBounds (H : ℕ → ℕ → ℕ) (A h : ℕ) (large : h≤A) (v : ℝ)
    (ray : Tendsto (fun k : ℕ => 2*(H (A*k) k : ℝ)/(k:ℝ)^2) atTop (𝓝 v))
    (bounds : ∀ n s, h≤n → n^2+2*s*h*n ≤ 2*H n s+s*h^2 ∧
      2*H n s ≤ (n+h*s+1)*(n+h*s+2)) :
    (A:ℝ)^2+2*h*A≤v ∧ v≤((A:ℝ)+h)^2 := by
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun k : ℕ => (A:ℝ)^2+2*h*A-(h:ℝ)^2*(k:ℝ)⁻¹)
      atTop (𝓝 ((A:ℝ)^2+2*h*A)) := by
    simpa using tendsto_const_nhds.sub (inv.const_mul ((h:ℝ)^2))
  have hi : Tendsto (fun k : ℕ => ((A:ℝ)+h+(k:ℝ)⁻¹)*((A:ℝ)+h+2*(k:ℝ)⁻¹))
      atTop (𝓝 (((A:ℝ)+h)^2)) := by
    simpa [sq] using (tendsto_const_nhds.add inv).mul
      (tendsto_const_nhds.add (inv.const_mul 2))
  have estimates (k : ℕ) (hk : 0<k) := bounds (A*k) k (large.trans (Nat.le_mul_of_pos_right A hk))
  constructor
  · apply le_of_tendsto_of_tendsto lo ray
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have kp : 0<(k:ℝ) := by exact_mod_cast hk
    have b := (Nat.cast_le (α := ℝ)).mpr (estimates k hk).1
    push_cast at b
    apply (le_div_iff₀ (sq_pos_of_pos kp)).mpr
    calc
      _ = ((A:ℝ)^2+2*h*A)*(k:ℝ)^2-(h:ℝ)^2*k := by field_simp
      _ ≤ _ := by linarith only [b]
  · apply le_of_tendsto_of_tendsto ray hi
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have kp : 0<(k:ℝ) := by exact_mod_cast hk
    have b := (Nat.cast_le (α := ℝ)).mpr (estimates k hk).2
    push_cast at b
    apply (div_le_iff₀ (sq_pos_of_pos kp)).mpr
    calc
      _ ≤ ((A:ℝ)*k+h*k+1)*(A*k+h*k+2) := b
      _ = _ := by field_simp

/-- For an actual unit-left-degree surface the mixed coefficient HJ is exactly
the degree of the full residual net. In particular HJ + 2 min(v,2) = λ + 6. -/
theorem planeUnitBranchMixedDegree (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (m : PlaneBranchPencilModel D) :
    d 1=(planeBranchNet m 0).totalDegree ∧ d 1+2*min m.v 2=m.l+6 := by
  let h := (planeBranchNet m 0).totalDegree
  let V := span ℂ (Set.range (planeBranchNet m))
  obtain ⟨degree,⟨f,fv,g,gv,fnz,gnz,cop⟩,pieces⟩ := planeUnitBranchHilbert D full m
  have bounds (n s : ℕ) (hn : h≤n) := planeNetHilbertBounds V (fg_span (Set.finite_range _))
    degree f g fv gv fnz gnz cop n s hn
  let A := d 2+h^2+h+1
  have pos : 0<A := by dsimp [A]; omega
  have large : h≤A := by dsimp [A]; omega
  have ray := mixed A 1 pos one_pos
  norm_num [Nat.factorial] at ray
  obtain ⟨lo,hi⟩ := netRayBounds (biHilbert D.a D.b) A h large (mixedVolume 2 d A 1) ray
    (fun n s hn => by rw [pieces]; exact bounds n s hn)
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,unit] at lo hi
  have lb : 2*h*A≤2*d 1*A+d 2 := by exact_mod_cast (by linarith only [lo] : 2*(h:ℝ)*A≤2*d 1*A+d 2)
  have ub : 2*d 1*A+d 2≤2*h*A+h^2 := by exact_mod_cast (by linarith only [hi] : 2*(d 1:ℝ)*A+d 2≤2*h*A+h^2)
  have equal : d 1=h := by
    rcases lt_trichotomy (d 1) h with under|same|above
    · have strict := Nat.mul_le_mul_right A (show d 1+1≤h from under)
      dsimp only [A] at lb strict
      nlinarith only [lb,strict]
    · exact same
    · have strict := Nat.mul_le_mul_right A (show h+1≤d 1 from above)
      dsimp only [A] at ub strict
      nlinarith only [ub,strict]
  exact ⟨equal,equal ▸ (planeUnitBranchDegrees D full m).2.2.2.1⟩

end
end SquareFreeQuintic
