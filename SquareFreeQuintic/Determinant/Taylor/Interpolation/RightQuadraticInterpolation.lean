/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.RightLinearInterpolation

/-! The right-degree-two slices. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

/-- Spatial orders of the `(λ,2)` rows for `λ ≤ 6`. -/
def rightQuadraticSliceDegree (l : ℕ) : ℕ :=
  [2,5,7,9,10,12,14][l]?.getD 0

private def remainingDegree (l : ℕ) (m : ℤ) : ℕ :=
  let a := l-laurentCostA m
  let b := laurentCostB m
  if b=0 then rightQuadraticSliceDegree a else if b=1 then rightLinearSliceDegree a else a

set_option maxRecDepth 10000 in
private theorem quadraticSliceCosts : ∀ l : Fin 7, ∀ m ∈ (boundaryLayers l 2).toFinset,
    remainingDegree l m+
      (((boundaryLayers l 2).toFinset.filter (fun t => 20-remainingDegree l t≤20-remainingDegree l m)).card-1)
      ≤ rightQuadraticSliceDegree l := by decide +kernel

/-- Order the first-coordinate slices by decreasing residual degree.
Each layer pays its residual spatial degree plus its Newton prefix. -/
theorem rightQuadraticSliceInterpolation (j l : ℕ) (hl : l ≤ 6) :
    Interpolates j l 2 (rightQuadraticSliceDegree l) := by
  induction j generalizing l with
  | zero =>
    intro f
    exact ⟨C (f 0),by simp,by intro x _; rw [Subsingleton.elim x 0,eval_C]⟩
  | succ j ih =>
    apply interpolateByCost (remainingDegree l) (fun m => 20-remainingDegree l m)
    intro m hm
    refine ⟨?_,quadraticSliceCosts ⟨l,by omega⟩ m (List.mem_toFinset.mpr hm)⟩
    have hb := (((boundaryLayers_spec l 2).2 m).mp hm).2
    by_cases h0 : laurentCostB m=0
    · simpa [remainingDegree,h0] using ih (l-laurentCostA m) (by omega)
    by_cases h1 : laurentCostB m=1
    · simpa [remainingDegree,h0,h1] using rightLinearSliceInterpolation j (l-laurentCostA m)
    have h2 : laurentCostB m=2 := by omega
    simpa [remainingDegree,h2] using (pureBoundaryUpper j (l-laurentCostA m) 0).1

end
end SquareFreeQuintic
