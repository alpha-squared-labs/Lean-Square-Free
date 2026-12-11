/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreePrimes
public import SquareFreeQuintic.Counting.Trees.Charts.ChartClassCount
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.AdaptiveFibres

/-! The one-stage growth of the counting tree with projected labels. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

/-- The two projective residues at every prime of a physical block or union. -/
def pairedResidueTuple (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) :
    letI (p : S) : Fact p.val.Prime := ⟨prime _ p.property⟩
    ∀ p : S, Projectivization (ZMod p.val) (Fin 5 → ZMod p.val) ×
      Projectivization (ZMod p.val) (Fin 5 → ZMod p.val) := by
  let (p : S) : Fact p.val.Prime := ⟨prime _ p.property⟩
  exact fun p => pairedResidueLabel p.val u

theorem pairedResidueTuple_eq_iff (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (u v : PrimitiveGridBlock × PrimitiveGridBlock) :
    pairedResidueTuple S prime u = pairedResidueTuple S prime v ↔ pairedResidueClass S u v := by
  constructor
  · intro eq p mem pos
    exact congrFun eq ⟨p,mem⟩
  · intro cls
    funext p
    exact cls p.val p.property (prime p.val p.property)

/-- The exact state after (i) steps of the same path used for prime
selection. This supplies both the stage and the current geometry. -/
def gridProjectedStageState (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (A : Fin r → Finset ℕ) (i : ℕ) (u : T.box) : GridPatchState ℂ GridProjectedNode d :=
  let D := gridProjectedTreePlan T L
  adaptiveStateAt (patchBlockKernel D u) (patchResidueNext D u.val) i 0 (start u) A

theorem gridProjectedStageState_succ (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (A : Fin r → Finset ℕ) (i : ℕ) (u : T.box) :
    let D := gridProjectedTreePlan T L
    let s := gridProjectedStageState T L start A i u
    gridProjectedStageState T L start A (i+1) u = patchResidueNext D u.val i s (patchBlockKernel D u i s A) := by
  simp only [gridProjectedStageState,adaptiveStateAt,Nat.zero_add]

theorem gridProjectedStageSpec (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (root : ∀ u : T.box, gridProjectedStateAt T L 0 u (start u))
    (A : Fin r → Finset ℕ) (i : ℕ) (hi : i ≤ r) (u : T.box) :
    let s := gridProjectedStageState T L start A i u
    gridProjectedStateAt T L i u s ∧ s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u := by
  have valid (j : ℕ) : gridProjectedStateAt T L j u (gridProjectedStageState T L start A j u) := by
    induction j with
    | zero => exact root u
    | succ j ih =>
      let D := gridProjectedTreePlan T L
      let s := gridProjectedStageState T L start A j u
      obtain ⟨q,sel,lab,state⟩ := ih
      have h : s = (some q,s.2) := Prod.ext sel rfl
      have step : gridProjectedStageState T L start A (j+1) u =
          patchResidueNext D u.val j s (patchBlockKernel D u j s A) :=
        gridProjectedStageState_succ T L start A j u
      have equal := step.trans (congrArg (fun t => patchResidueNext D u.val j t (patchBlockKernel D u j t A)) h)
      obtain ⟨_,_,good,_⟩ := gridProjectedNextState T L q u lab j s.2 A state
      exact equal.symm ▸ good
  exact ⟨valid i,adaptiveStateAt_mem_states _ _ r i 0 (start u) A hi⟩

/-- A child records both its exact state and all the residues retained
through this stage. This lets the next stage fix the entire past class. -/
def gridProjectedBlockChild (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridPatchState ℂ GridProjectedNode d) (A : Fin r → Finset ℕ) (i : ℕ)
    (prime : ∀ p ∈ cumulativeBlockPrimes A i, p.Prime) (u : T.box) :=
  let D := gridProjectedTreePlan T L
  let W := patchBlockKernel D u i s A
  (patchResidueNext D u.val i s W,pairedResidueTuple (cumulativeBlockPrimes A i) prime (T.dir u))

abbrev gridProjectedChildBudget (T : GridChartTree ι d) (i : ℕ) :=
  kernelCountBudget (T.degree i) T.dimension (gridTreeDegree T i) *
    patchCountBudget 8 0 T.dimension (kernelDegreeBudget (T.degree i) T.dimension (gridTreeDegree T i)) *
    (patchCountBudget 4 0 4 (32*gridTreeDegree T (i+1)))^2

private theorem sameKernel (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) (i : ℕ) (u v : T.box)
    (same : pairedResidueClass (cumulativeBlockPrimes A i) (T.dir u) (T.dir v)) :
    patchBlockKernel (gridProjectedTreePlan T L) v i (some s,V) A =
      patchBlockKernel (gridProjectedTreePlan T L) u i (some s,V) A := by
  let D := gridProjectedTreePlan T L
  change cellKernel (patchEvaluation D i s) _ = cellKernel (patchEvaluation D i s) _
  apply congrArg (cellKernel (patchEvaluation D i s))
  ext z
  constructor
  · rintro ⟨mem,patch,cls⟩
    exact ⟨mem,patch,fun p hp pr => (same p hp pr).trans (cls p hp pr)⟩
  · rintro ⟨mem,patch,cls⟩
    exact ⟨mem,patch,fun p hp pr => (same p hp pr).symm.trans (cls p hp pr)⟩

/-- With both the incoming state and the full cumulative residue fixed,
the only possible outputs are members of one bounded child list. -/
theorem gridProjectedFixedResidueChildren (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) (i : ℕ)
    (prime : ∀ p ∈ cumulativeBlockPrimes A i, p.Prime) (u : T.box) (points : Finset T.box)
    (same : ∀ v ∈ points, pairedResidueClass (cumulativeBlockPrimes A i) (T.dir u) (T.dir v))
    (valid : ∀ v ∈ points, gridProjectedStateAt T L i v (some s,V)) :
    (points.image (gridProjectedBlockChild T L (some s,V) A i prime)).card ≤ gridProjectedChildBudget T i := by
  let D := gridProjectedTreePlan T L
  let W (w : T.box) := patchBlockKernel D w i (some s,V) A
  let full (K : Submodule ℂ (Fin d → ℂ)) :=
    D.box.filter (fun z => D.onComponent s z ∧ ∀ f ∈ K, patchEvaluation D i s z f = 0)
  let children := D.cover i s (W u) (full (W u))
  let key (q : GridProjectedNode) :=
    ((some q,W u),pairedResidueTuple (cumulativeBlockPrimes A i) prime (T.dir u))
  have inside : points.image (gridProjectedBlockChild T L (some s,V) A i prime) ⊆ children.toFinset.image key := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
    obtain ⟨S,eq,lab,state⟩ := valid w hw
    have eq : S = s := (Option.some.inj eq).symm
    subst S
    obtain ⟨Q,selected,_,_,_,_⟩ := gridProjectedNextState T L s w lab i V A state
    have kernel : W w = W u := sameKernel T L s V A i u w (same w hw)
    have hit : (D.cover i s (W w) (full (W w))).find? (fun q => decide (D.onPatch q w.val)) = some Q := selected
    rw [kernel] at hit
    refine mem_image.mpr ⟨Q,List.mem_toFinset.mpr (List.mem_of_find?_eq_some hit),?_⟩
    refine Prod.ext (Prod.ext selected.symm kernel.symm) ?_
    exact (pairedResidueTuple_eq_iff _ prime _ _).mpr (same w hw)
  exact (card_le_card inside).trans (card_image_le.trans ((List.toFinset_card_le children).trans
    (gridProjectedChildCount T L i s (W u) (full (W u)))))

/-- From one incoming state and past residue class, the new labels cost the
physical residue count for that dimension times the uniform child bound. -/
theorem gridProjectedBlockStepCount (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) (i : Fin r)
    (prime : ∀ p ∈ A i, p.Prime) (primeCum : ∀ p ∈ cumulativeBlockPrimes A i.val, p.Prime)
    (u : T.box) (points : Finset T.box)
    (past : ∀ v ∈ points, pairedResidueClass (pastBlockPrimes A i.val) (T.dir u) (T.dir v))
    (state : gridChartStateAt T i.val u (some s.1,V))
    (valid : ∀ v ∈ points, gridProjectedStateAt T L i.val v (some s,V))
    (bad : T.box → ℤ) (good : ∀ v ∈ points, gridChartGoodAway T v (some s.1,V) (bad v))
    (M b : ℕ) (hM : 1 ≤ M) (upper : ∀ p ∈ A i, p ≤ M)
    (regular : ∀ v ∈ points, ((A i).filter (fun p : ℕ => (p : ℤ) ∣ bad v)).card ≤ b) :
    let h := affineDimension s.1.1
    let e := gridTreeDegree T i.val
    (points.image (gridProjectedBlockChild T L (some s,V) A i.val primeCum)).card ≤
      (2^(A i).card * ((e+1)^(8-h))^(A i).card * (2*M)^(h*(A i).card+8*b)) *
      gridProjectedChildBudget T i.val := by
  intro h e
  let label (v : T.box) := pairedResidueTuple (A i) prime (T.dir v)
  let child := gridProjectedBlockChild T L (some s,V) A i.val primeCum
  have fibre (k) (hk : k ∈ points.image label) :
      ((points.filter fun w => label w = k).image child).card ≤ gridProjectedChildBudget T i.val := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
    apply gridProjectedFixedResidueChildren T L s V A i.val primeCum v
    · intro w hw
      obtain ⟨hw,eq⟩ := mem_filter.mp hw
      have current := (pairedResidueTuple_eq_iff _ prime _ _).mp eq
      intro p hp pr
      rw [cumulativeBlockPrimes_eq_union] at hp
      rcases mem_union.mp hp with before | step
      · exact (past v hv p before pr).symm.trans (past w hw p before pr)
      · exact (current p step pr).symm
    · intro w hw
      exact valid w (mem_filter.mp hw).1
  obtain ⟨C,eq,_,_,_,onC,bd,_⟩ := state
  have same : C = s.1 := (Option.some.inj eq).symm
  subst C
  have labels := gridChartClassCount T points (fun _ => (some s.1,V)) s.1 (fun _ _ => rfl) bad good
    e M b bd onC (A i) prime hM upper regular
  exact (card_image_le_mul_fibers points label child _ fibre).trans (Nat.mul_le_mul_right _ labels)

end
end SquareFreeQuintic
