/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedPath
import Mathlib.Data.List.ProdSigma

/-! Refinement of the affine counting path by the fixed projected charts. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

abbrev GridProjectedNode := GridChartPiece × (Option GridProjectedPiece × Option GridProjectedPiece)

/-- Choose the first projected chart on an eligible side of the parent. -/
def gridProjectedSideLabel (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) (side : Bool) (u : ι) : Option GridProjectedPiece :=
  if gridChartProjectionDropsOne T C.1 side then gridChartSelectedProjection T side u (L.cover C.1 side)
  else none

/-- The two projected choices attached to a point on an ambient patch.
Only the relative-dimension-one sides have a projected chart. -/
def gridProjectedLabel (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) (u : ι) : Option GridProjectedPiece × Option GridProjectedPiece :=
  (gridProjectedSideLabel T L C false u, gridProjectedSideLabel T L C true u)

/-- The list of possible labels on one side of a parent. -/
def gridProjectedSideChoices (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) (side : Bool) : List (Option GridProjectedPiece) :=
  if gridChartProjectionDropsOne T C.1 side then (L.cover C.1 side).map some else [none]

/-- All possible label pairs for a single ambient piece, in a fixed order. -/
def gridProjectedNodes (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) : List GridProjectedNode :=
  ((gridProjectedSideChoices T L C false).product (gridProjectedSideChoices T L C true)).map (fun label => (C,label))

/-- Read the selected chart on an eligible side from the node's label pair. -/
theorem gridProjectedSelectedLabel (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : ι) (label : gridProjectedLabel T L s.1 u = s.2)
    (side : Bool) (drop : gridChartProjectionDropsOne T s.1.1 side) :
    gridChartSelectedProjection T side u (L.cover s.1.1 side) =
      (if side then s.2.2 else s.2.1) := by
  cases side
  · simpa [gridProjectedLabel,gridProjectedSideLabel,drop] using congrArg Prod.fst label
  · simpa [gridProjectedLabel,gridProjectedSideLabel,drop] using congrArg Prod.snd label

private theorem projectionChoices_spec (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) [C.1.IsPrime] (e : ℕ) (deg : affineDegree C.1 ≤ e) (side : Bool) :
    (gridProjectedSideChoices T L C side).length ≤ patchCountBudget 4 0 4 (32*e) ∧
      ∀ u : T.box, (∀ f ∈ C.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0) →
        gridProjectedSideLabel T L C side u ∈ gridProjectedSideChoices T L C side := by
  by_cases drop : gridChartProjectionDropsOne T C.1 side
  · have spec := L.valid C.1 side e deg drop
    simp only [gridProjectedSideChoices,gridProjectedSideLabel,ite_eq_left drop,List.length_map]
    refine ⟨spec.1,?_⟩
    intro u inside
    obtain ⟨Q,hQ,_⟩ := spec.2.2 u inside
    rw [hQ]
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hQ)
  · refine ⟨?_,?_⟩
    · simpa only [gridProjectedSideChoices,ite_eq_right drop,List.length_singleton] using (one_le_patchCountBudget 4 0 4 (32*e))
    · intro u _
      simp [gridProjectedSideChoices,gridProjectedSideLabel,drop]

/-- The split costs at most the square of the one-side cover bound and
every sample on the ambient piece has its prescribed label in the list. -/
theorem gridProjectedNodesSpec (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (C : GridChartPiece) [C.1.IsPrime] (e : ℕ) (deg : affineDegree C.1 ≤ e) :
    (gridProjectedNodes T L C).length ≤ (patchCountBudget 4 0 4 (32*e))^2 ∧
      ∀ u : T.box, (∀ f ∈ C.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0) →
        (C,gridProjectedLabel T L C u) ∈ gridProjectedNodes T L C := by
  obtain ⟨lenLeft,left⟩ := projectionChoices_spec T L C e deg false
  obtain ⟨lenRight,right⟩ := projectionChoices_spec T L C e deg true
  constructor
  · rw [gridProjectedNodes,List.length_map,pow_two]
    exact (List.length_product _ _).trans_le (Nat.mul_le_mul lenLeft lenRight)
  · intro u hu
    unfold gridProjectedNodes
    exact List.mem_map_of_mem (List.mem_product.mpr ⟨left u hu,right u hu⟩)

/-- Within one label pair, keep the original axes, directions, heights,
degree schedule and columns. The changing residue class does not enter here. -/
def gridProjectedNodeBox (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) : GridChartTree ι d :=
  { T with
    box := T.box.filter (fun u => gridProjectedLabel T L s.1 u = s.2)
    axes := fun u hu => T.axes u (mem_filter.mp hu).1
    height := fun u hu => T.height u (mem_filter.mp hu).1 }

/-- The usual kernel of the whole class, with a fixed projected label pair
as part of patch membership. The next ambient cover uses all rows on the
current label pair in the kernel zero locus. -/
def gridProjectedTreePlan (T : GridChartTree ι d) (L : GridChartProjectionCovers T) :
    GridPatchPlan ℂ ι GridProjectedNode d where
  box := T.box
  direction := T.dir
  onPatch s u := onGridPatch T.vars T.a T.b s.1.1 s.1.2 (T.dir u) ∧ gridProjectedLabel T L s.1 u = s.2
  onComponent s u := (∀ f ∈ s.1.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0) ∧
    gridProjectedLabel T L s.1 u = s.2
  sections i s := (chartTreePlan T).sections i s.1
  cover i s W full := (gridChartChildren (gridProjectedNodeBox T L s) i s.1 W full).flatMap (gridProjectedNodes T L)

/-- Restricting to the fixed labels identifies the actual refined kernel
with the existing grid-chart kernel on the restricted original box. -/
theorem gridProjectedKernelEq (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) :
    let G := gridProjectedNodeBox T L s
    let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    patchBlockKernel (gridProjectedTreePlan T L) u i (some s,V) A =
      patchBlockKernel (chartTreePlan G) z i (some s.1,V) A := by
  intro G z
  change cellKernel (patchEvaluation (chartTreePlan G) i s.1) _ = cellKernel (patchEvaluation (chartTreePlan G) i s.1) _
  apply congrArg (cellKernel (patchEvaluation (chartTreePlan G) i s.1))
  ext x
  simp only [Set.mem_ofPred_eq, gridProjectedTreePlan, G, gridProjectedNodeBox, chartTreePlan, mem_filter]
  tauto

private theorem find_projected_child (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (u : ι) (children : List GridChartPiece) (Q : GridChartPiece)
    (selected : children.find? (fun C => decide (onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u))) = some Q)
    (labelMem : (Q,gridProjectedLabel T L Q u) ∈ gridProjectedNodes T L Q) :
    (children.flatMap (gridProjectedNodes T L)).find? (fun s => decide ((gridProjectedTreePlan T L).onPatch s u)) =
      some (Q,gridProjectedLabel T L Q u) := by
  let p (C : GridChartPiece) := decide (onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u))
  let q (s : GridProjectedNode) := decide ((gridProjectedTreePlan T L).onPatch s u)
  have parent (C : GridChartPiece) (s : GridProjectedNode) (mem : s ∈ gridProjectedNodes T L C) :
      s.1 = C := by
    unfold gridProjectedNodes at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have miss (C : GridChartPiece) (no : ¬ p C) : (gridProjectedNodes T L C).find? q = none := by
    apply List.find?_eq_none.mpr
    intro s mem hs
    have on := (of_decide_eq_true hs : (gridProjectedTreePlan T L).onPatch s u).1
    rw [parent C s mem] at on
    exact no (decide_eq_true on)
  have hit (yes : p Q) : (gridProjectedNodes T L Q).find? q = some (Q,gridProjectedLabel T L Q u) := by
    cases res : (gridProjectedNodes T L Q).find? q with
    | none =>
      exact False.elim ((List.find?_eq_none.mp res _ labelMem)
        (decide_eq_true ⟨of_decide_eq_true yes,rfl⟩))
    | some s =>
      have fixed := parent Q s (List.mem_of_find?_eq_some res)
      have lab := (of_decide_eq_true (show q s from List.find?_some res) : (gridProjectedTreePlan T L).onPatch s u).2
      exact congrArg some (Prod.ext fixed ((congrArg (fun C => gridProjectedLabel T L C u) fixed).symm.trans lab).symm)
  change children.find? p = some Q at selected
  change (children.flatMap (gridProjectedNodes T L)).find? q = _
  induction children with
  | nil => simp at selected
  | cons C children ih =>
    rw [List.flatMap_cons,List.find?_append]
    by_cases yes : p C
    · rw [List.find?_cons_of_pos yes] at selected
      obtain rfl := Option.some.inj selected
      simp only [hit yes,Option.some_or]
    · rw [List.find?_cons_of_neg yes] at selected
      simpa only [miss C yes,Option.none_or] using ih selected

/-- The refined next step has exactly the underlying ambient child computed
by the existing chart plan on the parent label box. The child then receives
its own fixed projected labels. -/
theorem gridProjectedNextEq (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt T i u (some s.1,V)) :
    let G := gridProjectedNodeBox T L s
    let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    let W := patchBlockKernel (gridProjectedTreePlan T L) u i (some s,V) A
    let q := patchResidueNext (chartTreePlan G) z.val i (some s.1,V) W
    let next := patchResidueNext (gridProjectedTreePlan T L) u.val i (some s,V) W
    next.1 = q.1.map (fun C => (C,gridProjectedLabel T L C u)) := by
  intro G z W q next
  obtain ⟨C,hC,prime,dim,deg,_,_,hit⟩ := state
  have same : C = s.1 := (Option.some.inj hC).symm
  subst C
  have kernel := gridProjectedKernelEq T L s u label i V A
  have new := gridChartNext G z i s.1 V A prime dim deg hit
  dsimp only at kernel new
  change W = patchBlockKernel (chartTreePlan G) z i (some s.1,V) A at kernel
  rw [← kernel] at new
  obtain ⟨Q,selected,valid,_,_,_,_⟩ := new
  have sel : q.1 = some Q := selected
  have facts : gridChartStateAt G (i+1) z q := valid
  obtain ⟨Q',sameQ,pr,_,degree,_,_,onQ⟩ := facts
  have same : Q' = Q := Option.some.inj (sameQ.symm.trans sel)
  subst Q'
  let _ : Q.1.IsPrime := pr
  have mem := (gridProjectedNodesSpec T L Q (gridTreeDegree T (i+1)) degree).2 u onQ.1
  let full := G.box.filter (fun x => (chartTreePlan G).onComponent s.1 x ∧
    ∀ f ∈ W, patchEvaluation (chartTreePlan G) i s.1 x f = 0)
  have fullEq : (gridProjectedTreePlan T L).box.filter (fun x => (gridProjectedTreePlan T L).onComponent s x ∧
      ∀ f ∈ W, patchEvaluation (gridProjectedTreePlan T L) i s x f = 0) = full := by
    let onParent (x : ι) := (chartTreePlan G).onComponent s.1 x
    let inLabel (x : ι) := gridProjectedLabel T L s.1 x = s.2
    let zero (x : ι) := ∀ f ∈ W, patchEvaluation (chartTreePlan G) i s.1 x f = 0
    ext x
    have inG : x ∈ G.box ↔ x ∈ T.box ∧ inLabel x := by
      change x ∈ T.box.filter inLabel ↔ _
      exact mem_filter
    rw [mem_filter]
    unfold full
    rw [mem_filter,inG]
    change (x ∈ T.box ∧ (onParent x ∧ inLabel x) ∧ zero x) ↔
      (x ∈ T.box ∧ inLabel x) ∧ onParent x ∧ zero x
    tauto
  rw [sel,Option.map_some]
  change ((gridChartChildren G i s.1 W _).flatMap (gridProjectedNodes T L)).find?
    (fun p => decide ((gridProjectedTreePlan T L).onPatch p u)) = some (Q,gridProjectedLabel T L Q u)
  rw [fullEq]
  exact find_projected_child T L u _ Q sel mem

/-- The ambient cover and the two projected label menus multiply the
number of child patches by a factor depending only on the degree schedule. -/
theorem gridProjectedChildCount (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (i : ℕ) (s : GridProjectedNode) (W : Submodule ℂ (Fin d → ℂ)) (full : Finset ι) :
    ((gridProjectedTreePlan T L).cover i s W full).length ≤
      kernelCountBudget (T.degree i) T.dimension (gridTreeDegree T i) *
      patchCountBudget 8 0 T.dimension (kernelDegreeBudget (T.degree i) T.dimension (gridTreeDegree T i)) *
      (patchCountBudget 4 0 4 (32*gridTreeDegree T (i+1)))^2 := by
  let G := gridProjectedNodeBox T L s
  change ((gridChartChildren G i s.1 W full).flatMap (gridProjectedNodes T L)).length ≤ _
  unfold gridChartChildren
  split
  · rename_i existsL
    have data := existsL.choose_spec
    have size (C : GridChartPiece) (mem : C ∈ existsL.choose) :
        (gridProjectedNodes T L C).length ≤ (patchCountBudget 4 0 4 (32*gridTreeDegree T (i+1)))^2 := by
      obtain ⟨pr,_,_,_,_,deg,_,_⟩ := data.2.1 C mem
      let _ : C.1.IsPrime := pr
      exact (gridProjectedNodesSpec T L C _ deg).1
    exact (list_flatMap_length_le _ _ _ size).trans (Nat.mul_le_mul_right _ data.1)
  · simp

end
end SquareFreeQuintic
