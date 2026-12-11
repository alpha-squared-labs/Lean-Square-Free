/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTree

/-! Geometric validity of the counting path with projected labels. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

def gridProjectedStateAt (T : GridChartTree ι d) (L : GridChartProjectionCovers T) (i : ℕ)
    (u : ι) (s : GridPatchState ℂ GridProjectedNode d) : Prop :=
  ∃ Q, s.1 = some Q ∧ gridProjectedLabel T L Q.1 u = Q.2 ∧
    gridChartStateAt T i u (some Q.1,s.2)

/-- Lift the ambient roots with the same fixed projected labels that are
used at every subsequent stage. -/
def gridProjectedStart (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridChartPiece d) (u : T.box) :
    GridPatchState ℂ GridProjectedNode d :=
  ((start u).1.map (fun C => (C,gridProjectedLabel T L C u)),(start u).2)

theorem gridProjectedStartValid (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridChartPiece d)
    (root : ∀ u : T.box, gridChartStateAt T 0 u (start u)) (u : T.box) :
    gridProjectedStateAt T L 0 u (gridProjectedStart T L start u) := by
  obtain ⟨C,eqn,pr,dim,deg,on,bd,hit⟩ := root u
  exact ⟨(C,gridProjectedLabel T L C u),by simp [gridProjectedStart,eqn],rfl,
    C,rfl,pr,dim,deg,on,bd,hit⟩

/-- Each refined child stays in its ambient parent and satisfies the
original next-stage degree and height bounds. -/
theorem gridProjectedNextState (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt T i u (some s.1,V)) :
    let D := gridProjectedTreePlan T L
    let W := patchBlockKernel D u i (some s,V) A
    let next := patchResidueNext D u.val i (some s,V) W
    ∃ Q, next.1 = some Q ∧ gridProjectedStateAt T L (i+1) u next ∧
      s.1.1 ≤ Q.1.1 ∧ gridChartCuts T i s.1 W ⊆ Q.1.1 ∧ affineDimension Q.1.1 ≤ affineDimension s.1.1 := by
  intro D W next
  let G := gridProjectedNodeBox T L s
  let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
  have contents := state
  obtain ⟨C,same,prime,dim,deg,_,_,hit⟩ := contents
  have same : C = s.1 := (Option.some.inj same).symm
  subst C
  have kernel : W = patchBlockKernel (chartTreePlan G) z i (some s.1,V) A :=
    gridProjectedKernelEq T L s u label i V A
  have step := gridChartNext G z i s.1 V A prime dim deg hit
  dsimp only at step
  rw [← kernel] at step
  obtain ⟨Q,selected,nextValid,sub,inside,dims,_⟩ := step
  let q := patchResidueNext (chartTreePlan G) z.val i (some s.1,V) W
  have selected : q.1 = some Q := selected
  have nextValid : gridChartStateAt G (i+1) z q := nextValid
  have eqn : next.1 = q.1.map (fun C => (C,gridProjectedLabel T L C u)) :=
    gridProjectedNextEq T L s u label i V A state
  rw [selected,Option.map_some] at eqn
  obtain ⟨R,eqR,valid,dm,dg,on,bd,hR⟩ := nextValid
  have same : R = Q := Option.some.inj (eqR.symm.trans selected)
  subst R
  exact ⟨(Q,gridProjectedLabel T L Q u),eqn,⟨_,eqn,rfl,Q,rfl,valid,dm,dg,on,bd,hR⟩,sub,inside,dims⟩

/-- For every choice of blocks, the whole refined path consists of valid
ambient charts and their prescribed fixed projected labels. -/
theorem gridProjectedPath (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (root : ∀ u : T.box, gridProjectedStateAt T L 0 u (start u))
    (A : Fin r → Finset ℕ) (u : T.box)
    (q : GridPatchState ℂ GridProjectedNode d) (hq : q ∈ patchBlockPath (gridProjectedTreePlan T L) start A u) :
    ∃ i ≤ r, gridProjectedStateAt T L i u q := by
  let D := gridProjectedTreePlan T L
  have path (n i : ℕ) (s : GridPatchState ℂ GridProjectedNode d) (hs : gridProjectedStateAt T L i u s)
      (h : q ∈ adaptiveStates (patchBlockKernel D u) (patchResidueNext D u.val) n i s A) :
      ∃ j ≤ i+n, gridProjectedStateAt T L j u q := by
    induction n generalizing s i with
    | zero =>
      have eqn : q = s := by simpa [adaptiveStates] using h
      exact ⟨i,by omega,eqn ▸ hs⟩
    | succ n ih =>
      rw [adaptiveStates,List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i,by omega,hs⟩
      · obtain ⟨C,eqn,label,state⟩ := hs
        rcases s with ⟨o,V⟩
        change o = some C at eqn
        subst o
        obtain ⟨_,_,valid,_⟩ := gridProjectedNextState T L C u label i V A state
        obtain ⟨j,hj,hvalid⟩ := ih (i+1) _ valid h
        exact ⟨j,by omega,hvalid⟩
  obtain ⟨j,hj,h⟩ := path r 0 (start u) (root u) hq
  exact ⟨j,by omega,h⟩

end
end SquareFreeQuintic
