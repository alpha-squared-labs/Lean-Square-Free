/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeGrowth
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedTreeCuts
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection

/-! Sum the actual refined tree with terminal charges at any stage. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
open scoped Classical
noncomputable section

variable {ι : Type} {d r : ℕ}

/-- The full cumulative residue class on the current labelled patch. -/
def gridProjectedClassPoints (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (i : ℕ) (A : Fin r → Finset ℕ) : Finset T.box :=
  univ.filter (fun z => (gridProjectedTreePlan T L).onPatch s z ∧
    pairedResidueClass (cumulativeBlockPrimes A i) (T.dir u) (T.dir z))

/-- Counting the full class in the original box is identical to counting
the original rows of the restricted node's cumulative class. -/
theorem gridProjectedClassPoints_card (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (A : Fin r → Finset ℕ) :
    let G := gridProjectedNodeBox T L s
    let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    (gridProjectedClassPoints T L s u i A).card =
      (Set.range (fun v : GridChartClass G z i s.1 A => v.val.val)).ncard := by
  intro G z
  have same : Set.range (fun v : GridChartClass G z i s.1 A => v.val.val) =
      Subtype.val '' (↑(gridProjectedClassPoints T L s u i A) : Set T.box) := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨hit,lab⟩ := mem_filter.mp v.val.property
      exact ⟨⟨v.val.val,hit⟩,mem_filter.mpr ⟨mem_univ _,⟨v.property.1,lab⟩,v.property.2⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨_,⟨on,lab⟩,res⟩ := mem_filter.mp hv
      exact ⟨⟨⟨v.val,mem_filter.mpr ⟨v.property,lab⟩⟩,on,res⟩,rfl⟩
  rw [same,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]

private theorem card_le_of_fibre_bound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (C : ℝ)
    (bound : ∀ b ∈ S.image f, ((S.filter (fun a => f a=b)).card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ (S.image f).card*C := by
  rw [card_eq_sum_card_fiberwise (s := S) (t := S.image f) (f := f) (fun x hx => mem_image_of_mem _ hx),
    Nat.cast_sum]
  exact (sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul])

set_option maxHeartbeats 2500000 in
/-- A bound on each physical split and a bound on any early leaf give
the product of the stage costs. Every charge is for a subset of a full
cumulative class. A stage already below its target dimension uses the
monotonicity of the selected child. -/
theorem gridProjectedTreeLeafCount (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (root : ∀ u : T.box, gridProjectedStateAt T L 0 u (start u))
    (A : Fin r → Finset ℕ) (primes : ∀ i p, p ∈ A i → p.Prime) (points : Finset T.box)
    (dim : T.dimension ≤ r) (B : ℝ) (hB : 0 ≤ B) (growth : Fin r → ℝ) (hg : ∀ i, 1 ≤ growth i)
    (split : ∀ (i : Fin r) (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ))
      (u : T.box) (Q : Finset T.box), u ∈ Q → Q ⊆ points → affineDimension s.1.1 ≤ r-i.val →
      (∀ z ∈ Q, gridProjectedStageState T L start A i z = (some s,V)) →
      (∀ z ∈ Q, pairedResidueClass (pastBlockPrimes A i.val) (T.dir u) (T.dir z)) →
      ∀ h : ∀ p ∈ cumulativeBlockPrimes A i.val,p.Prime,
        ((Q.image (gridProjectedBlockChild T L (some s,V) A i h)).card:ℝ) ≤ growth i)
    (stop : ∀ (i : Fin r) (u : T.box), u ∈ points → ∀ s V,
      gridProjectedStageState T L start A i u = (some s,V) → affineDimension s.1.1 = r-i.val →
      gridProjectedStrictChild T L s u i V A ∨ ((gridProjectedClassPoints T L s u i A).card:ℝ) ≤ B)
    (terminal : ∀ (Q : Finset T.box) (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)), Q ⊆ points →
      (∀ z ∈ Q, gridProjectedStageState T L start A r z = (some s,V)) → affineDimension s.1.1 = 0 → (Q.card:ℝ) ≤ B) :
    (points.card:ℝ) ≤ (univ.image start).card*B*(∏ i,growth i) := by
  let state := gridProjectedStageState T L start A
  have valid (i : ℕ) (hi : i ≤ r) (z : T.box) := (gridProjectedStageSpec T L start root A i hi z).1
  let allowance (i : ℕ) := B*(∏ k ∈ univ.filter (fun k : Fin r => i≤k.val),growth k)
  have allowance_pos (i : ℕ) : B ≤ allowance i :=
    le_mul_of_one_le_right hB (one_le_prod₀ (fun k _ => hg k))
  have allowance_step (i : Fin r) : allowance i.val = growth i*allowance (i.val+1) := by
    have factors : (univ.filter fun k : Fin r => i.val≤k.val) = insert i (univ.filter fun k : Fin r => i.val+1≤k.val) := by
      ext j
      by_cases eq : j=i
      · subst j
        simp
      · have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
        simp only [mem_filter,mem_univ,true_and,mem_insert,eq,false_or]
        omega
    dsimp only [allowance]
    rw [factors,prod_insert (by simp)]
    ring
  have bound (n i : ℕ) (total : i+n=r) (Q : Finset T.box) (u : T.box) (mem : u ∈ Q)
      (sub : Q ⊆ points) (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)) (rank : affineDimension s.1.1 ≤ n)
      (here : ∀ z ∈ Q, state i z = (some s,V))
      (past : ∀ z ∈ Q, pairedResidueClass (pastBlockPrimes A i) (T.dir u) (T.dir z)) :
      (Q.card:ℝ) ≤ allowance i := by
    induction n generalizing i Q u s V with
    | zero =>
      have eq : i = r := by omega
      subst i
      exact (terminal Q s V sub here (Nat.eq_zero_of_le_zero rank)).trans (allowance_pos r)
    | succ n ih =>
      have small : i < r := by omega
      let index : Fin r := ⟨i,small⟩
      have pc (p : ℕ) (mem : p ∈ cumulativeBlockPrimes A i) : p.Prime := by
        obtain ⟨k,_,hp⟩ := mem_biUnion.mp mem
        exact primes k p hp
      let key := gridProjectedBlockChild T L (some s,V) A i pc
      have next (z : T.box) (hz : z ∈ Q) : (key z).1 = state (i+1) z := by
        change _ = gridProjectedStageState T L start A (i+1) z
        rw [gridProjectedStageState_succ]
        rw [show gridProjectedStageState T L start A i z = (some s,V) from here z hz]
        rfl
      have fibres (k) (hk : k ∈ Q.image key) : ((Q.filter (fun z => key z=k)).card:ℝ) ≤ allowance (i+1) := by
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
        let R := Q.filter (fun z => key z=key v)
        have hin : v ∈ R := mem_filter.mpr ⟨hv,rfl⟩
        have smaller : R ⊆ Q := filter_subset _ _
        have row : gridProjectedStateAt T L i v (some s,V) := (here v hv) ▸ valid i small.le v
        obtain ⟨parent,eqParent,lab,old⟩ := row
        have same : parent=s := (Option.some.inj eqParent).symm
        subst parent
        obtain ⟨s',selected,_,_,_,nextRank⟩ := gridProjectedNextState T L s v lab i V A old
        have pick : (key v).1.1=some s' := selected
        have sameResidue (z : T.box) (hz : z ∈ R) :
            pairedResidueClass (cumulativeBlockPrimes A i) (T.dir v) (T.dir z) :=
          (pairedResidueTuple_eq_iff _ pc _ _).mp (congrArg Prod.snd (mem_filter.mp hz).2.symm)
        by_cases dimNext : affineDimension s'.1.1 ≤ n
        · apply ih (i+1) (by omega) R v hin (smaller.trans sub) s' (key v).1.2 dimNext
          · intro z hz
            rw [← next z (smaller hz),(mem_filter.mp hz).2]
            exact Prod.ext pick rfl
          · intro z hz
            rw [pastBlockPrimes_succ]
            exact sameResidue z hz
        · have exactDim : affineDimension s.1.1 = r-index.val := by change _ = r-i; omega
          rcases stop index v (sub hv) s V (here v hv) exactDim with cut | paid
          · obtain ⟨s'',sel,_,less⟩ := cut
            have same : s'' = s' := Option.some.inj (sel.symm.trans pick)
            subst s''
            omega
          · have incl : R ⊆ gridProjectedClassPoints T L s v i A := by
              intro z hz
              have row : gridProjectedStateAt T L i z (some s,V) := (here z (smaller hz)) ▸ valid i small.le z
              obtain ⟨parent,eq,lab',C,eqC,_,_,_,_,_,on⟩ := row
              have parentEq : parent=s := (Option.some.inj eq).symm
              subst parent
              obtain rfl := Option.some.inj eqC
              exact mem_filter.mpr ⟨mem_univ _,⟨on,lab'⟩,sameResidue z hz⟩
            exact ((Nat.cast_le.mpr (card_le_card incl)).trans paid).trans (allowance_pos (i+1))
      rw [allowance_step index]
      exact (card_le_of_fibre_bound Q key _ fibres).trans (mul_le_mul_of_nonneg_right
        (split index s V u Q mem sub (by change _ ≤ r-i; omega) here past pc) (hB.trans (allowance_pos _)))
  have rootBound (s) (hs : s ∈ points.image start) :
      (((points.filter fun z => start z=s).card):ℝ) ≤ allowance 0 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨p,eq,_,C,eqC,_,size,_,_,_,_⟩ := root u
    let Q := points.filter (fun z => start z=start u)
    apply bound r 0 (by simp) Q u (mem_filter.mpr ⟨hu,rfl⟩) (filter_subset _ _) p (start u).2
    · have same : C=p.1 := (Option.some.inj eqC).symm
      exact same ▸ (size.trans dim)
    · intro z hz
      exact ((mem_filter.mp hz).2).trans (Prod.ext eq rfl)
    · intro z _ p hp
      simp at hp
  have proof := card_le_of_fibre_bound points start _ rootBound
  have roots : (points.image start).card ≤ (univ.image start).card := card_le_card (image_mono start (subset_univ _))
  have le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr roots) (hB.trans (allowance_pos 0)))
  calc
    _ ≤ (univ.image start).card*allowance 0 := proof.trans le
    _ = _ := by simp [allowance,mul_assoc]

end
end SquareFreeQuintic
