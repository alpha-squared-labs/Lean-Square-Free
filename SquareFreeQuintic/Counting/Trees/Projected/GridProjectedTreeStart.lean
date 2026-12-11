/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.BalancedGridTreeStart
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeState

/-! Initial degree and root bounds for balanced boxes with projected labels. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical NumberField

/-- Attaching projected labels to the ambient roots multiplies their
number by a constant controlled by the initial degree budget. -/
theorem gridProjectedRootCount {ι : Type*} {d : ℕ} (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (R : List GridChartPiece) (e : ℕ) (bound : gridTreeDegree T 0 ≤ e) :
    let start : T.box → GridPatchState ℂ GridChartPiece d := fun u =>
      (R.find? (fun C => decide (onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u))),⊥)
    (∀ u : T.box, gridChartStateAt T 0 u (start u)) →
    (univ.image (gridProjectedStart T L start)).card ≤ R.length*(patchCountBudget 4 0 4 (32*e))^2 := by
  intro start valid
  let roots := R.filter (fun C => decide (C.1.IsPrime ∧ affineDegree C.1 ≤ e))
  let nodes := roots.flatMap (gridProjectedNodes T L)
  let state (q : GridProjectedNode) : GridPatchState ℂ GridProjectedNode d := (some q,⊥)
  have incl : univ.image (gridProjectedStart T L start) ⊆ nodes.toFinset.image state := by
    intro q hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hq
    obtain ⟨C,selected,prime,_,deg,_,_,hit⟩ := valid u
    let _ : C.1.IsPrime := prime
    have degree : affineDegree C.1 ≤ e := deg.trans (by exact_mod_cast bound)
    have hR : C ∈ R := List.mem_of_find?_eq_some selected
    have hroot : C ∈ roots := List.mem_filter.mpr ⟨hR,decide_eq_true ⟨prime,degree⟩⟩
    have mem := (gridProjectedNodesSpec T L C e degree).2 u hit.1
    refine mem_image.mpr ⟨(C,gridProjectedLabel T L C u),List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨C,hroot,mem⟩),?_⟩
    change state (C,gridProjectedLabel T L C u) = ((start u).1.map _,(start u).2)
    rw [selected,Option.map_some]
  have length : nodes.length ≤ roots.length*(patchCountBudget 4 0 4 (32*e))^2 := by
    apply list_flatMap_length_le
    intro C mem
    have props : C.1.IsPrime ∧ affineDegree C.1 ≤ e :=
      of_decide_eq_true (List.mem_filter.mp mem).2
    let _ : C.1.IsPrime := props.1
    exact (gridProjectedNodesSpec T L C e props.2).1
  exact (card_le_card incl).trans (card_image_le.trans ((List.toFinset_card_le _).trans
    (length.trans (Nat.mul_le_mul_right _ (List.length_filter_le ..)))))

/-- Start the refined tree on an actual balanced box. The common stage cap,
monomial column size and number of initial states are fixed before the box.
Each stage reserves the degrees needed for proper projected strata. -/
theorem balancedProjectedGridTreeStart {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (μp : 0<μ)
    (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance)
    (stages : ℕ) (required : ℕ → ℕ → ℕ) :
    ∃ (rootCount columns degreeCap : ℕ) (height : ℝ), 1≤height ∧
      ∀ (X η : ℝ), 1≤X → 0≤η → η≤5 → ∀ (M : ℕ) (l b : Fin 5) (cells : (Fin 4 → ℤ) × (Fin 4 → ℤ))
      {ι : Type} (points : Finset ι) (sample : points → ℕ × 𝓞 K × 𝓞 K),
      (∀ z, X≤(sample z).1 ∧ balancedIntegralInput T θ μ balance (sample z)) →
      (∀ z, integralGridLabel T M (sample z)=((l,b),cells)) →
      (∀ z k, ‖T.σ k ((sample z).2.1:K)‖ ≤ H*X^(η/5) ∧
        ‖T.σ k ((sample z).2.2:K)‖ ≤ J*X^((5-2*η)/5)) →
      ∃ (G : GridChartTree ι columns) (sameBox : G.box=points)
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        G.dimension=5 ∧ G.H=height*X ∧ box.cells=cells ∧
        (∀ z : G.box, box.sample z=sample ⟨z.val,sameBox ▸ z.property⟩) ∧
        (∀ i<stages, (max 3 (gridTreeDegree G i) ≤ G.degree i ∧ required i (gridTreeDegree G i) ≤ G.degree i ∧
            patchDegreeBudget 4 0 4 (32*gridTreeDegree G i) ≤ G.degree i) ∧
          ∀ C (P : MvPolynomial (Fin 8) ℂ), P.totalDegree≤G.degree i →
            ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) ∧
        (∀ i ≤ stages, gridTreeDegree G i ≤ degreeCap) ∧
        (∀ i < stages, G.degree i ≤ degreeCap) ∧
        ∃ (L : GridChartProjectionCovers G) (start : G.box → GridPatchState ℂ GridProjectedNode columns),
          (∀ u : G.box, gridProjectedStateAt G L 0 u (start u)) ∧ (univ.image start).card ≤ rootCount := by
  obtain ⟨rc,cols,D,scale,hscale,boxes⟩ :=
    balancedGridTreeStartBounded T f θ model μ μp H J balance hp jp bp stages
      (fun i e => max (required i e) (patchDegreeBudget 4 0 4 (32*e)))
  refine ⟨rc*(patchCountBudget 4 0 4 (32*D))^2,cols,D,scale,hscale,?_⟩
  intro X η hX e0 e5 M l b cells ι points sample balanced label sizes
  obtain ⟨G,same,box,dim,height,cell,rows,stage,degree,coldegree,R,len,root⟩ :=
    boxes X η hX e0 e5 M l b cells points sample balanced label sizes
  obtain ⟨L⟩ := gridChartProjectionCovers G
  let ambient : G.box → GridPatchState ℂ GridChartPiece cols := fun u =>
    (R.find? (fun C => decide (onGridPatch G.vars G.a G.b C.1 C.2 (G.dir u))),⊥)
  refine ⟨G,same,box,dim,height,cell,rows,?_,degree,coldegree,L,gridProjectedStart G L ambient,
    gridProjectedStartValid G L ambient root,?_⟩
  · intro i hi
    obtain ⟨⟨base,cap⟩,span⟩ := stage i hi
    exact ⟨⟨base,(Nat.le_max_left ..).trans cap,(Nat.le_max_right ..).trans cap⟩,span⟩
  · exact (gridProjectedRootCount G L R D (degree 0 (Nat.zero_le _)) root).trans (Nat.mul_le_mul_right _ len)

end
end SquareFreeQuintic
