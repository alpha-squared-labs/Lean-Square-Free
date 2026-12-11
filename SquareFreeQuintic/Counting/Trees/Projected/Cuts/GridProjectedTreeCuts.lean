/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeState
public import SquareFreeQuintic.Geometry.Charts.ChartProjectedBranch

/-! Geometric cuts on the actual cumulative classes of the refined path. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical NumberField

variable {ι : Type} {d r : ℕ}

abbrev gridProjectedStrictChild (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (i : ℕ)
    (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) : Prop :=
  let D := gridProjectedTreePlan T L
  let W := patchBlockKernel D u i (some s,V) A
  let next := patchResidueNext D u.val i (some s,V) W
  ∃ Q, next.1 = some Q ∧ gridProjectedStateAt T L (i+1) u next ∧ affineDimension Q.1.1 < affineDimension s.1.1

/-- Any dimension drop on the restricted original box gives the same
ambient child and dimension drop in the refined path. -/
theorem gridProjectedStrictChildOfNodeBox (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt T i u (some s.1,V)) :
    let G := gridProjectedNodeBox T L s
    let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    gridChartStrictChild G z i s.1 V A → gridProjectedStrictChild T L s u i V A := by
  intro G z drop
  let D := gridProjectedTreePlan T L
  let W := patchBlockKernel D u i (some s,V) A
  let next := patchResidueNext D u.val i (some s,V) W
  let q := patchResidueNext (chartTreePlan G) z.val i (some s.1,V) W
  have kernel : W = patchBlockKernel (chartTreePlan G) z i (some s.1,V) A :=
    gridProjectedKernelEq T L s u label i V A
  dsimp only [gridChartStrictChild] at drop
  rw [← kernel] at drop
  obtain ⟨R,selected,_,dim⟩ := drop
  have selected : q.1 = some R := selected
  have eqn : next.1 = q.1.map (fun C => (C,gridProjectedLabel T L C u)) :=
    gridProjectedNextEq T L s u label i V A state
  rw [selected,Option.map_some] at eqn
  obtain ⟨Q,eqQ,valid,_,_,_⟩ := gridProjectedNextState T L s u label i V A state
  have same : Q = (R,gridProjectedLabel T L R u) := Option.some.inj (eqQ.symm.trans eqn)
  exact ⟨Q,eqQ,valid,same.symm ▸ dim⟩

/-- A lower projected label cuts the whole refined cumulative class,
including when the unrefined class contains points on other strata. -/
theorem gridProjectedLowerStratumDrop (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt T i u (some s.1,V))
    (side : Bool) (drop : gridChartProjectionDropsOne T s.1.1 side) (Q : GridProjectedPiece)
    (selected : (if side then s.2.2 else s.2.1) = some Q)
    (lt : affineDimension Q.1 < affineDimension (chartProjectionIdeal s.1.1 (gridChartProjection T side)))
    (room : patchDegreeBudget 4 0 4 (32*gridTreeDegree T i) ≤ T.degree i)
    (spanCols : ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree ≤ T.degree i →
      ∃ c, Fintype.linearCombination ℂ (T.columns i s.1) c = f) :
    gridProjectedStrictChild T L s u i V A := by
  apply gridProjectedStrictChildOfNodeBox T L s u label i V A state
  let G := gridProjectedNodeBox T L s
  let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
  change gridChartStrictChild G z i s.1 V A
  have contents := state
  obtain ⟨C,same,prime,_,deg,_,_,_⟩ := contents
  have eqC : C = s.1 := (Option.some.inj same).symm
  subst C
  let _ : s.1.1.IsPrime := prime
  have spec := L.valid s.1.1 side (gridTreeDegree T i) deg drop
  have found (w : ι) (lab : gridProjectedLabel T L s.1 w = s.2) :
      gridChartSelectedProjection T side w (L.cover s.1.1 side) = some Q :=
    (gridProjectedSelectedLabel T L s w lab side drop).trans selected
  obtain ⟨pr,inside,_,degree,_,_⟩ := spec.2.1 Q (List.mem_of_find?_eq_some (found u label))
  let _ : Q.1.IsPrime := pr
  apply gridChartProjectedStratumDrop G z i s.1 V A state (gridChartProjection T side) spanCols
    Q.1 inside lt (degree.trans (by exact_mod_cast room))
  intro w f hf
  let p : T.box := ⟨w.val.val,(mem_filter.mp w.val.property).1⟩
  obtain ⟨R,sel,onR⟩ := spec.2.2 p w.property.1.1
  have same : R = Q := Option.some.inj (sel.symm.trans (found p (mem_filter.mp w.val.property).2))
  subst R
  exact onR.1 f hf

/-- All balanced integral sample data restrict along a projected node's
label without changing any representative, height or direction box. -/
def gridProjectedBalancedBox {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (G : GridChartTree ι d) (L : GridChartProjectionCovers G) (s : GridProjectedNode)
    {θ : 𝓞 K} {μ M : ℕ} {X η H J balance : ℝ} {l b : Fin 5}
    (box : GridChartBalancedBox T G θ μ M X η H J balance l b) :
    GridChartBalancedBox T (gridProjectedNodeBox G L s) θ μ M X η H J balance l b := by
  let original (z : (gridProjectedNodeBox G L s).box) : G.box := ⟨z.val,(mem_filter.mp z.property).1⟩
  exact {
    sample := fun z => box.sample (original z)
    content := fun z => box.content (original z)
    cells := box.cells
    balanced := fun z => box.balanced (original z)
    label := fun z => box.label (original z)
    leftRep := fun z => box.leftRep (original z)
    rightRep := fun z => box.rightRep (original z)
    height := fun z => box.height (original z) }

end
end SquareFreeQuintic
