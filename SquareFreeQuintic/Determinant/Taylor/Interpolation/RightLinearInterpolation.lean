/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.BoundaryInterpolation

/-! The right-degree-one slice bounds, including the finite small rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

/-- Uniform upper degrees for the zero time layer of a (λ,1) relation. -/
def rightLinearSliceDegree (l : ℕ) : ℕ :=
  if l=0 then 1 else if l=1 then 3 else if l=2 then 5 else if l=3 then 6
  else if l=4 then 8 else if l=5 then 9 else if l=6 then 11 else 2*l

private def remaining (l : ℕ) (m : ℤ) : ℕ :=
  if 0≤m then rightLinearSliceDegree (l-m.toNat) else l-laurentCostA m

private def layerOrder (m : ℤ) : ℕ :=
  if m=0 then 0 else if m=1 then 1 else if m= -2 then 2 else if m= -1 then 3 else m.toNat+2

private theorem smallSliceCosts : ∀ l : Fin 7, ∀ m ∈ (boundaryLayers l 1).toFinset,
    remaining l m+(((boundaryLayers l 1).toFinset.filter (fun t => 20-remaining l t≤20-remaining l m)).card-1)
      ≤ rightLinearSliceDegree l := by decide +kernel

private theorem largeSliceCost (l : ℕ) (large : 7≤l) (m : ℤ) (mem : m∈boundaryLayers l 1) :
    remaining l m+(((boundaryLayers l 1).toFinset.filter (fun t => layerOrder t≤layerOrder m)).card-1)≤2*l := by
  let S := (boundaryLayers l 1).toFinset.filter (fun t => layerOrder t≤layerOrder m)
  have lo (t) (ht : t∈boundaryLayers l 1) : -2≤t ∧ t≤l := by
    obtain ⟨ha,hb⟩ := ((boundaryLayers_spec l 1).2 t).mp ht
    have e := laurentCanonical t
    omega
  have inj {a b : ℤ} (ha : -2≤a) (hb : -2≤b) (eqn : layerOrder a=layerOrder b) : a=b := by
    simp only [layerOrder] at eqn
    split_ifs at eqn <;> omega
  have card : S.card≤layerOrder m+1 := by
    rw [←card_range (layerOrder m+1)]
    exact card_le_card_of_injOn layerOrder (fun x hx => mem_range.mpr (by have := (mem_filter.mp hx).2; omega))
      (fun a ha b hb eqn => inj (lo _ (List.mem_toFinset.mp (mem_filter.mp ha).1)).1
        (lo _ (List.mem_toFinset.mp (mem_filter.mp hb).1)).1 eqn)
  have range := lo m mem
  have budget : remaining l m+layerOrder m≤2*l := by
    unfold remaining layerOrder rightLinearSliceDegree laurentCostA laurentCostB
    split_ifs <;> omega
  change remaining l m+(S.card-1)≤2*l
  omega

/-- First-coordinate interpolation in every dimension, including
degree 9 at (5,1), degree 11 at (6,1), and 2λ at every λ ≥ 7. -/
theorem rightLinearSliceInterpolation (j l : ℕ) : Interpolates j l 1 (rightLinearSliceDegree l) := by
  induction j generalizing l with
  | zero =>
    intro f
    exact ⟨C (f 0),by simp,by intro x _; rw [Subsingleton.elim x 0,eval_C]⟩
  | succ j ih =>
    have bounds (m : ℤ) (hm : m∈boundaryLayers l 1) :
        Interpolates j (l-laurentCostA m) (1-laurentCostB m) (remaining l m) := by
      have h := ((boundaryLayers_spec l 1).2 m).mp hm
      by_cases sign : 0≤m
      · have b : laurentCostB m=0 := by unfold laurentCostB; omega
        have a : laurentCostA m=m.toNat := by rw [laurentCostA,b]; simp
        simpa [remaining,sign,a,b] using ih (l-m.toNat)
      · have b : laurentCostB m=1 := by unfold laurentCostB at *; omega
        simpa [remaining,sign,b] using (pureBoundaryUpper j (l-laurentCostA m) 0).1
    by_cases large : 7≤l
    · apply interpolateByCost (remaining l) layerOrder
      intro m hm
      have degree : rightLinearSliceDegree l=2*l := by unfold rightLinearSliceDegree; split_ifs <;> omega
      exact ⟨bounds m hm,degree.symm ▸ largeSliceCost l large m hm⟩
    · apply interpolateByCost (remaining l) (fun m => 20-remaining l m)
      exact fun m hm => ⟨bounds m hm,smallSliceCosts ⟨l,by omega⟩ m (List.mem_toFinset.mpr hm)⟩

end
end SquareFreeQuintic
