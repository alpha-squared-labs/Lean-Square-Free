/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedStageCount

/-! The one-stage exponent on the actual projected counting path. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {ι : Type*} {d r : ℕ}

private theorem kernelBudgets_mono {d D : ℕ} (h : ℕ) (degree : d ≤ D) :
    ∀ {e E : ℕ}, e ≤ E →
      kernelDegreeBudget d h e ≤ kernelDegreeBudget D h E ∧
      kernelCountBudget d h e ≤ kernelCountBudget D h E := by
  induction h with
  | zero =>
    intro e E he
    exact ⟨he,le_rfl⟩
  | succ h ih =>
    intro e E he
    have step := Nat.mul_le_mul degree he
    obtain ⟨dnext,cnext⟩ := ih step
    exact ⟨max_le_max he dnext,Nat.add_le_add_left (Nat.mul_le_mul step cnext) 1⟩

private theorem patchCount_mono (n h : ℕ) : Monotone (patchCountBudget n 0 h) := by
  induction h with
  | zero => exact fun _ _ _ => le_rfl
  | succ h ih =>
    intro e E he
    have step : patchNextDegree n 0 e ≤ patchNextDegree n 0 E := by
      simp only [patchNextDegree,max_eq_left (Nat.zero_le _)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ he) he
    exact Nat.add_le_add_left (Nat.mul_le_mul step (ih step)) 1

/-- The child budget is uniform when the column degrees and the two ambient
degree budgets are bounded before choosing the moving box. -/
theorem gridProjectedChildBudget_le (T : GridChartTree ι d) (i h D : ℕ)
    (dimension : T.dimension = h) (cols : T.degree i ≤ D)
    (current : gridTreeDegree T i ≤ D) (next : gridTreeDegree T (i+1) ≤ D) :
    gridProjectedChildBudget T i ≤ kernelCountBudget D h D *
      patchCountBudget 8 0 h (kernelDegreeBudget D h D) * (patchCountBudget 4 0 4 (32*D))^2 := by
  obtain ⟨degree,count⟩ := kernelBudgets_mono h cols current
  rw [gridProjectedChildBudget,dimension]
  exact Nat.mul_le_mul (Nat.mul_le_mul count (patchCount_mono 8 h degree))
    (Nat.pow_le_pow_left (patchCount_mono 4 4 (Nat.mul_le_mul_left 32 next)) 2)

/-- On the actual refined path, the number of children of one incoming
state and residue class has exponent (a+2γ)(q+8κ). Its constant is fixed
by the uniform degree and block-size bounds, before X and the box. -/
theorem gridProjectedBlockStepPowerCost (D N q h : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0<K ∧ ∀ (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
      (s : GridProjectedNode) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ) (i : Fin r),
      T.dimension=h → T.degree i.val≤D → gridTreeDegree T i.val≤D → gridTreeDegree T (i.val+1)≤D →
      affineDimension s.1.1≤q →
      ∀ (_prime : ∀ p ∈ A i, p.Prime) (primeCum : ∀ p ∈ cumulativeBlockPrimes A i.val, p.Prime)
        (u : T.box) (points : Finset T.box),
        (∀ v ∈ points, pairedResidueClass (pastBlockPrimes A i.val) (T.dir u) (T.dir v)) →
        gridChartStateAt T i.val u (some s.1,V) →
        (∀ v ∈ points, gridProjectedStateAt T L i.val v (some s,V)) →
        ∀ bad : T.box → ℤ, (∀ v ∈ points, gridChartGoodAway T v (some s.1,V) (bad v)) →
        ∀ (M b : ℕ), 1≤M → (∀ p ∈ A i, p≤M) →
        (∀ v ∈ points, ((A i).filter (fun p : ℕ => (p : ℤ) ∣ bad v)).card ≤ b) →
        ∀ X ζ a γ κ : ℝ, 1≤X → 0≤ζ → 0≤κ → κ≤1 → (A i).card≤N → (b:ℝ)≤κ*(A i).card →
        ζ*(A i).card≤a+2*γ → (M:ℝ)≤C*X^ζ →
        ((points.image (gridProjectedBlockChild T L (some s,V) A i.val primeCum)).card : ℝ) ≤
          K*X^((a+2*γ)*(q+8*κ)) := by
  let factor := (D+1)^8
  let limit := kernelCountBudget D h D * patchCountBudget 8 0 h (kernelDegreeBudget D h D) *
      (patchCountBudget 4 0 4 (32*D))^2
  have fpos : 1 ≤ factor := by dsimp [factor]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨K,hK,power⟩ := patchBlockPowerCost factor q N fpos C hC
  refine ⟨K*((limit:ℝ)+1),by positivity,?_⟩
  intro T L s V A i dimension cols current next rank pBlock pCum u points past state valid bad good
    M b hM upper regular X ζ a γ κ hX hζ hκ κle num badCount width size
  let n := (A i).card
  let e := gridTreeDegree T i.val
  let k := affineDimension s.1.1
  let tuples := (2^n*factor^n*(2*M)^(q*n+8*b) : ℕ)
  have tupleBound : 2^n*((e+1)^(8-k))^n*(2*M)^(k*n+8*b) ≤ tuples := by
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact (Nat.pow_le_pow_left (Nat.succ_le_succ current) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le ..))
    · exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right _ rank) _)
  have raw := gridProjectedBlockStepCount T L s V A i pBlock pCum u points past state valid bad good M b hM upper regular
  have childBound := gridProjectedChildBudget_le T i.val h D dimension cols current next
  have count : (points.image (gridProjectedBlockChild T L (some s,V) A i.val pCum)).card ≤ tuples*limit :=
    raw.trans (Nat.mul_le_mul tupleBound childBound)
  have scaled := power X ζ a γ κ n b M hX hζ hκ κle num badCount width size
  calc
    _ ≤ (tuples:ℝ)*(limit:ℝ) := by exact_mod_cast count
    _ ≤ (K*X^((a+2*γ)*(q+8*κ)))*(limit:ℝ) := mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg _)
    _ = (K*(limit:ℝ))*X^((a+2*γ)*(q+8*κ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le) (by positivity)

end
end SquareFreeQuintic
