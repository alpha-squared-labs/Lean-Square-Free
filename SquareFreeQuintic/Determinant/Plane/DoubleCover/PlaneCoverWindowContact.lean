/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLimit
import all SquareFreeQuintic.Determinant.Taylor.Interpolation.BoundaryInterpolation
import Mathlib.Tactic

/-! The projected relations used by the small plane-cover rows. -/

@[expose] public section
namespace SquareFreeQuintic

noncomputable section

/-- The time and contact weights used for the
paired equations of right degree two. -/
def planeCoverAnalyticRow (l : ℕ) (w z D : ℝ) : Prop :=
  (l=2 ∧ z=6*w ∧ D=7*w) ∨ (l=3 ∧ z=6*w ∧ D=9*w) ∨ (l=4 ∧ z=5*w ∧ D=10*w)

private def layerOrder : ℕ → ℕ → ℕ
  | 2,0 => 7
  | 2,1 => 1
  | 3,0 => 9
  | 3,1 => 3
  | 4,0 => 10
  | 4,1 => 5
  | _,_ => 0

private theorem planeCoverLayerInterpolation (r l : ℕ) (hr : r≤3) (lo : 2≤l) (hi : l≤4)
    (k : WindowTimeOrder l 2) :
    Interpolates (r+1) (l-2*k.val) (2-k.val) (layerOrder l k.val) := by
  intro f
  obtain ⟨P,deg,values⟩ := table_fit (r+1) (by omega) (l-2*k.val) (2-k.val) (by omega) (by omega) f
  refine ⟨P,deg.trans ?_,values⟩
  interval_cases l <;> fin_cases k <;> interval_cases r <;> decide

/-- The actual normalized projected relation has the weight given by the
window table. This holds along sequences where the time scale vanishes
and any number of earlier layers cancel. -/
theorem planeCoverWindowContact {r l : ℕ} (hr : r≤3) (roots : Fin (r+1) → ℂ)
    (w z D H : ℝ) (hw : 0≤w) (one : 1≤H) (row : planeCoverAnalyticRow l w z D)
    (S : Set (windowEquationParameters r l 2 → ℂ))
    (data : ∀ p∈S, ‖p (.inl none)‖≤H ∧ ∀ j : Fin r, 1/H≤‖p (.inl (some j))‖ ∧ ‖p (.inl (some j))‖≤H) :
    ∀ v∈pairedRelationLimits (windowClearedEquation l 2 roots) S,
      ∃ m,Finsupp.weight (Option.elim' z (fun _ : Fin r => w)) m≤D ∧ v m≠0 := by
  have limits : 2≤l ∧ l≤4 := by
    rcases row with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  refine windowTimeLayerLimitOrder roots z w D H one hw (fun k => layerOrder l k.val)
    (planeCoverLayerInterpolation r l hr limits.1 limits.2) ?_ S data
  intro k
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    fin_cases k <;> norm_num [layerOrder] <;> linarith

end
end SquareFreeQuintic
