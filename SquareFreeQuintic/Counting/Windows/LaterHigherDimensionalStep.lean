/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fourfolds.LaterFourfoldWindowParent
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedTreeCuts

/-! The first two steps on the later windows' actual projected counting path. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

/-- On the original class of an actual projected node, the five- and
four-dimensional cuts use the same stage degree and starting scale. -/
theorem gridProjectedLaterHighWindowStep {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (hf : IrreducibleQuintic f) (θ : 𝓞 K)
    (model : RootModel f θ) (μ cap : ℕ) (μp : 0 < μ) (H J balance : ℝ)
    (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (row : LaterWindowRow) (η j : ℝ), η ∈ laterWindowInterval row →
      ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) → ∀ (left right : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
      (_box : GridChartBalancedBox T G θ μ M X η H J balance left right)
      (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box) (_label : gridProjectedLabel G L s.1 u=s.2)
      (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree ≤ G.degree i → gridTreeDegree G i ≤ cap → gridChartStateAt G i u (some s.1,V) →
      ∀ q : Fin 5, (q=3 ∨ q=4) → affineDimension s.1.1=q.val+1 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i s.1) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some s.1,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents row η j q) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      gridProjectedStrictChild G L s u i V blocks := by
  obtain ⟨fourDegree,four⟩ := gridChartLaterFourfoldDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨fiveDegree,five⟩ := gridChartLaterFivefoldDrop T θ model μ H J balance hp jp bp
  refine ⟨max (max 3 cap) (max fourDegree fiveDegree),?_⟩
  filter_upwards [four,five] with X four five
  intro row η j window M mesh left right ι d r G L box s prime u label i V blocks room capBound state q rank
    dim span bad good S subset primes avoids product
  apply gridProjectedStrictChildOfNodeBox G L s u label i V blocks state
  let G' := gridProjectedNodeBox G L s
  let u' : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
  let box' := gridProjectedBalancedBox T G L s box
  have fit : max 3 (gridTreeDegree G' i) ≤ G'.degree i :=
    (max_le_max le_rfl capBound).trans ((le_max_left ..).trans room)
  change gridChartStrictChild G' u' i s.1 V blocks
  rcases gridChartResolveBalancedParent f hf model μp bp box' u' i s.1 V blocks state fit span with
    drop | ⟨D,_,roots,⟨coords⟩⟩
  · exact drop
  have root (k : Fin 5) : D.θ k = T.σ k (θ:K) := congrFun roots k
  rcases rank with rfl | rfl
  · have fits := (le_max_left fourDegree fiveDegree).trans ((le_max_right (max 3 cap) _).trans room)
    exact four row η j window M mesh left right G' box' i u' s.1 V blocks fits capBound state dim span
      bad good S subset primes avoids product D root coords
  · have fits := (le_max_right fourDegree fiveDegree).trans ((le_max_right (max 3 cap) _).trans room)
    exact five row η j window M mesh left right G' box' i u' s.1 V blocks fits state dim span
      bad good S subset primes avoids product D root coords

end
end SquareFreeQuintic
