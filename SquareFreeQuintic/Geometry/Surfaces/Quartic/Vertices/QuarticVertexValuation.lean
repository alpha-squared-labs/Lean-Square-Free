/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! The valuations over a left vertex at which a right coordinate ratio varies. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
open Finset Fin.NatCast

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The left ratios reduce to the coordinate vertex, and a right ratio
in a live right chart has residue outside the constant field. -/
structure VertexRightValuation (a b : Fin 5 → K) (p : Fin 5) where
  ring : ValuationSubring K
  constants : ∀ c : ℂ, algebraMap ℂ K c ∈ ring
  leftVanishing : ∀ i, i ≠ p → a i / a p ∈ ring.nonunits
  rightPivot : Fin 5
  rightIndex : Fin 5
  rightIntegral : ∀ i, b i / b rightPivot ∈ ring
  rightNonconstant : ∀ c : ℂ, b rightIndex / b rightPivot - algebraMap ℂ K c ∉ ring.nonunits

private theorem transportVertexRightValuation {a b : Fin 5 → K} (v : Fin 5)
    (liveA : ∀ i, a i ≠ 0) (liveB : ∀ i, b i ≠ 0)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (constant : ∀ c, τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c))
    (left : ∀ i, τ (a i) = a (π i) / a (π 0))
    (right : ∀ i, τ (b i) = b (π i) / b (π 0))
    (Q : VertexRightValuation a b v) : Nonempty (VertexRightValuation a b (π v)) := by
  let W := Q.ring.comap τ.symm.toRingHom
  have member (x : K) : τ x ∈ W ↔ x ∈ Q.ring := by
    change τ.symm (τ x) ∈ Q.ring ↔ _
    rw [τ.symm_apply_apply]
  have small (x : K) : τ x ∈ W.nonunits ↔ x ∈ Q.ring.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_nonunits_iff_or,
      map_eq_zero_iff τ τ.injective,←map_inv₀,member]
  have leftRatio (i j : Fin 5) : τ (a i / a j) = a (π i) / a (π j) := by
    rw [map_div₀,left,left,div_div_div_cancel_right₀ (liveA _)]
  have rightRatio (i j : Fin 5) : τ (b i / b j) = b (π i) / b (π j) := by
    rw [map_div₀,right,right,div_div_div_cancel_right₀ (liveB _)]
  refine ⟨⟨W,?_,?_,π Q.rightPivot,π Q.rightIndex,?_,?_⟩⟩
  · intro c
    obtain ⟨c,rfl⟩ := σ.surjective c
    rw [←constant,member]
    exact Q.constants c
  · intro j hj
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [←leftRatio,small]
    exact Q.leftVanishing _ (fun eq => hj (congrArg π eq))
  · intro j
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [←rightRatio,member]
    exact Q.rightIntegral _
  · intro c
    obtain ⟨c,rfl⟩ := σ.surjective c
    rw [←rightRatio,←constant,←map_sub,small]
    exact Q.rightNonconstant c

/-- The quintic root cycle sends a varying valuation over one vertex
to varying valuations over all five vertices of the actual branch. -/
theorem quarticVertexValuationOrbit (D : Branch K) (v : Fin 5)
    (Q : VertexRightValuation D.a D.b v) :
    ∀ j : Fin 5, Nonempty (VertexRightValuation D.a D.b j) := by
  obtain ⟨ρ,σ,τ,π,shift,coef,_,act⟩ := branchFiveCycle D
  let p := ρ.symm v
  have orbit (n : ℕ) : Nonempty (VertexRightValuation D.a D.b (ρ (p+(n : Fin 5)))) := by
    induction n with
    | zero => simpa [p] using (show Nonempty (VertexRightValuation D.a D.b v) from ⟨Q⟩)
    | succ n ih =>
      obtain ⟨q⟩ := ih
      have moved := transportVertexRightValuation _ (fun i => (D.unitCoords i).1)
        (fun i => (D.unitCoords i).2) σ.toRingEquiv τ π coef
        (fun i => (act i).2.1) (fun i => (act i).2.2) q
      simpa only [shift,Nat.cast_succ,add_assoc] using moved
  intro j
  let d := ρ.symm j-p
  have atJ : ρ (p+(d.val : Fin 5)) = j := by simp [d,add_sub_cancel]
  simpa only [atJ] using orbit d.val

omit [Algebra ℂ K] in
/-- A nonpivot coordinate of least positive order divides all the
nonpivot coordinates in the valuation ring. -/
theorem vertexValuationLeftMinimum (a : Fin 5 → K) (live : ∀ i, a i ≠ 0)
    (p : Fin 5) (V : ValuationSubring K) :
    ∃ t : Fin 5, t ≠ p ∧ ∀ i, i ≠ p → a i / a t ∈ V := by
  let S := (univ : Finset (Fin 5)).erase p
  have nonempty : S.Nonempty := ⟨p.succAbove 0,mem_erase.mpr ⟨Fin.succAbove_ne p 0,mem_univ _⟩⟩
  obtain ⟨t,ht,largest⟩ := exists_max_image S (fun j => V.valuation (a j)) nonempty
  refine ⟨t,(mem_erase.mp ht).1,fun i hi => ?_⟩
  apply V.mem_of_valuation_le_one
  rw [Valuation.map_div,div_le_one₀ ((map_ne_zero V.valuation).mpr (live t)).pos]
  exact largest i (mem_erase.mpr ⟨hi,mem_univ _⟩)

/-- In five coordinates at most five unordered pairs can delete a chosen
coordinate at one of the two omitted vertices. -/
theorem vertexValuationOmittedPair (t : Fin 5 → Fin 5) :
    ∃ p q : Fin 5, p ≠ q ∧ t p ≠ q ∧ t q ≠ p := by
  classical
  let A := (univ : Finset (Fin 5)).image (fun p => (p,t p))
  let B := (univ : Finset (Fin 5)).image (fun q => (t q,q))
  let all := (univ : Finset (Fin 5)).offDiag
  have ten : (A ∪ B).card ≤ 10 := (card_union_le A B).trans (by
    have a : A.card ≤ 5 := by simpa [A] using (card_image_le (s := (univ : Finset (Fin 5))) (f := fun p => (p,t p)))
    have b : B.card ≤ 5 := by simpa [B] using (card_image_le (s := (univ : Finset (Fin 5))) (f := fun q => (t q,q)))
    omega)
  have twenty : all.card = 20 := by simp [all,offDiag_card]
  obtain ⟨⟨p,q⟩,hab,hn⟩ := exists_mem_notMem_of_card_lt_card (show (A ∪ B).card < all.card by omega)
  refine ⟨p,q,(mem_offDiag.mp hab).2.2,?_,?_⟩
  · rintro rfl
    exact hn (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  · rintro h
    exact hn (mem_union_right _ (mem_image.mpr ⟨q,mem_univ _,Prod.ext h rfl⟩))

end
end SquareFreeQuintic
