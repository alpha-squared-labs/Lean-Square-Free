/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreeState

/-! Joint prime selection for the counting tree with fixed projected labels. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

/-- Read the ambient chart and the preceding kernel from a labelled state. -/
def gridProjectedAmbientState (s : GridPatchState ℂ GridProjectedNode d) :
    GridPatchState ℂ GridChartPiece d := (s.1.map Prod.fst,s.2)

/-- The original ambient and projected modular tests come from one integer
function on the refined path, uniformly over every possible deletion. -/
theorem gridProjectedPathObstructions (D : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ B : ℕ, ∀ (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
      (start : T.box → GridPatchState ℂ GridProjectedNode d),
      (∀ u : T.box, gridProjectedStateAt T L 0 u (start u)) → (∀ i ≤ r, gridTreeDegree T i ≤ D) →
      ∃ minor : T.box → GridPatchState ℂ GridProjectedNode d → ℤ,
        ∀ (u : T.box) (A : Fin r → Finset ℕ) (s : GridPatchState ℂ GridProjectedNode d),
          s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u →
          minor u s ≠ 0 ∧ |(minor u s:ℝ)| ≤ C*T.H^B ∧
          gridChartGoodAway T u (gridProjectedAmbientState s) (minor u s) ∧
          gridChartProjectedGoodAway T L u (gridProjectedAmbientState s) (minor u s) := by
  obtain ⟨C,hC,B,bound⟩ := gridChartProjectedStateObstruction (ι := ι) (d := d) D
  refine ⟨C,hC,B,?_⟩
  intro T L start root stages
  have chooseState (u : T.box) (s : GridPatchState ℂ GridProjectedNode d) :
      ∃ v : ℤ, (∃ i ≤ r, gridProjectedStateAt T L i u s) →
        v ≠ 0 ∧ |(v:ℝ)| ≤ C*T.H^B ∧ gridChartGoodAway T u (gridProjectedAmbientState s) v ∧
        gridChartProjectedGoodAway T L u (gridProjectedAmbientState s) v := by
    by_cases valid : ∃ i ≤ r, gridProjectedStateAt T L i u s
    · obtain ⟨i,hi,Q,sel,_,geom⟩ := valid
      have h : gridProjectedAmbientState s = (some Q.1,s.2) := by simp [gridProjectedAmbientState,sel]
      obtain ⟨v,nz,sz,g⟩ := bound T L u (gridProjectedAmbientState s) ⟨i, h.symm ▸ geom,stages i hi⟩
      exact ⟨v,fun _ => ⟨nz,sz,g⟩⟩
    · exact ⟨1,fun h => (valid h).elim⟩
  choose minor spec using chooseState
  exact ⟨minor,fun u A s hs => spec u s (gridProjectedPath T L start root A u s hs)⟩

/-- Select the blocks on the refined path itself. At least half of the
original box survives simultaneously in every block. -/
theorem gridProjectedRegularBlocks (D : ℕ) (hr : 0 < r) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    (w γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ ζ C X₀ : ℝ, 0 < ζ ∧ 1 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ < X → ∀ (T : GridChartTree ι d)
      (L : GridChartProjectionCovers T) (start : T.box → GridPatchState ℂ GridProjectedNode d),
      (∀ u : T.box, gridProjectedStateAt T L 0 u (start u)) →
      (∀ i ≤ r, gridTreeDegree T i ≤ D) → T.H ≤ X^w →
      ∃ (minor : T.box → GridPatchState ℂ GridProjectedNode d → ℤ) (A : Fin r → Finset ℕ),
        (∀ u s, s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u →
          minor u s ≠ 0 ∧ gridChartGoodAway T u (gridProjectedAmbientState s) (minor u s) ∧
          gridChartProjectedGoodAway T L u (gridProjectedAmbientState s) (minor u s)) ∧
        (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
        ∃ good : Finset T.box, (T.box.card : ℝ)/2 ≤ good.card ∧ ∀ u ∈ good, ∀ i,
          (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath (gridProjectedTreePlan T L) start A u).map (minor u)).prod)).card : ℝ)
            ≤ κ*(A i).card := by
  obtain ⟨K,hK,B,bound⟩ := gridProjectedPathObstructions (ι := ι) (d := d) (r := r) D
  obtain ⟨ζ,C,hζ,hC,select⟩ := patchRegularPrimeBlocks (K := ℂ) (ι := ι) (σ := GridProjectedNode)
    r d hr a ha (1+w*B) γ κ hγ hκ
  refine ⟨ζ,C,K,hζ,hC,hK,?_⟩
  intro X hX T L start root stages height
  have pos := zero_lt_one.trans_le (hK.trans hX.le)
  obtain ⟨minor,good⟩ := bound T L start root stages
  have scale : K*T.H^B ≤ X^(1+w*(B : ℝ)) := calc
    _ ≤ X*(X^w)^B := mul_le_mul hX.le (pow_le_pow_left₀ (zero_le_one.trans T.one_le) height B)
      (pow_nonneg (zero_le_one.trans T.one_le) _) pos.le
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_one,Real.rpow_mul pos.le,Real.rpow_natCast]
  obtain ⟨A,width,disj,primes,points,many,reg⟩ := select X (hK.trans_lt hX) (gridProjectedTreePlan T L) start minor
    (fun u A s hs => ⟨(good u A s hs).1,(good u A s hs).2.1.trans scale⟩)
  exact ⟨minor,A,fun u s hs => ⟨(good u A s hs).1,(good u A s hs).2.2⟩,width,disj,primes,points,many,reg⟩

end
end SquareFreeQuintic
