/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterSurfaceFibreParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.LaterThreefoldFullParent
public import SquareFreeQuintic.Counting.Windows.Threefolds.CentralThreefoldWindow
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedTreeCuts
public import SquareFreeQuintic.Geometry.Branches.BranchProjectionDimension
public import SquareFreeQuintic.Counting.Trees.Charts.ChartConstantInput

/-! The three-dimensional stages of the later windows on the refined path. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

/-- The later threefold stages exhaust the two surface projections,
full projection, and constant input. All geometric cuts act on the
cumulative class in the same projected node. -/
theorem gridProjectedLaterThreefoldWindowStep {K : Type} [Field K] [NumberField K]
    (F : IntPoly) (hf : IrreducibleQuintic F) (T : IntegralEmbeddingChart K 5) {f : IntPoly}
    (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap a₀ : ℕ) (μp : 0 < μ) (ap : 0 < a₀) (H J balance : ℝ)
    (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      ∀ (row : LaterWindowRow) (η j : ℝ), η ∈ laterWindowInterval row → 0 ≤ j →
      ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) → ∀ (l b : Fin 5) {d r : ℕ}
      (G : GridChartTree (ℕ×ℕ) d) (L : GridChartProjectionCovers G)
      (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      (∀ z : G.box, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (box.sample z).1 = a₀*z.val.1) →
      ∀ (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box) (label : gridProjectedLabel G L s.1 u=s.2)
      (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree ≤ G.degree i → gridTreeDegree G i ≤ cap → gridChartStateAt G i u (some s.1,V) →
      affineDimension s.1.1=3 →
      (∀ g : MvPolynomial (Fin 8) ℂ, g.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i s.1) v=g) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some s.1,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents row η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      let G' := gridProjectedNodeBox G L s
      let u' : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
      let pairs : Set (ℕ×ℕ) := Set.range (fun z : GridChartClass G' u' i s.1 blocks => z.val.val)
      gridProjectedStrictChild G L s u i V blocks ∨ (pairs.Finite ∧ pairs.ncard ≤ 6) := by
  obtain ⟨fullDegree,full⟩ := gridChartRightThreefoldFullDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨fibreDegree,fibre⟩ := gridChartLaterThreefoldFibreDrop T θ model μ cap H J balance hp jp bp
  obtain ⟨centralDegree,central⟩ := gridChartCentralThreefoldFullDrop T θ model μ cap H J balance hp jp bp
  let degree := max (max 3 cap) (max (max fullDegree centralDegree) fibreDegree)
  refine ⟨degree,?_⟩
  filter_upwards [full,central,fibre,gridChartConstantInputPairs F hf] with X full central fibre constant
  intro P pw row η j window hj M mesh l b d r G L box inputs s prime u label i V blocks room capBound
    state dim span bad good S subset primes avoids product G' u' pairs
  let box' := gridProjectedBalancedBox T G L s box
  have fit : max 3 (gridTreeDegree G' i) ≤ G'.degree i :=
    (max_le_max le_rfl capBound).trans ((le_max_left (max 3 cap) _).trans room)
  have transfer := gridProjectedStrictChildOfNodeBox G L s u label i V blocks state
  rcases gridChartResolveBalancedParent f hf' model μp bp box' u' i s.1 V blocks state fit span with
    drop | ⟨D,_,roots,⟨coords⟩⟩
  · exact Or.inl (transfer drop)
  have root (k : Fin 5) : D.θ k = T.σ k (θ:K) := congrFun roots k
  by_cases time : Transcendental ℂ D.n
  · left
    apply transfer
    have rank : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ s.1.1)) = (2+1:ℕ) :=
      (gridParentDimension s.1.1).trans (congrArg Nat.cast dim)
    rcases branchProjectionRankCases D 2 rank time with hfull | left | right
    · have enoughRight : fullDegree ≤ G.degree i := by dsimp [degree] at room; omega
      have enoughCentral : centralDegree ≤ G.degree i := by dsimp [degree] at room; omega
      cases row
      · exact central true η j window hj M mesh l b G' box' i u' s.1 V blocks enoughCentral capBound state dim span
          bad good S subset primes avoids product D root hfull coords
      · exact central false η j window hj M mesh l b G' box' i u' s.1 V blocks enoughCentral capBound state dim span
          bad good S subset primes avoids product D root hfull coords
      · exact full η j window hj M mesh l b G' box' i u' s.1 V blocks enoughRight capBound state dim span
          bad good S subset primes avoids product D root hfull coords
    · have enough : fibreDegree ≤ G.degree i := by dsimp [degree] at room; omega
      exact fibre row η j window hj M mesh l b G' box' i u' s.1 V blocks enough capBound state dim span
        bad good S subset primes avoids product D root coords false left
    · have enough : fibreDegree ≤ G.degree i := by dsimp [degree] at room; omega
      exact fibre row η j window hj M mesh l b G' box' i u' s.1 V blocks enough capBound state dim span
        bad good S subset primes avoids product D root coords true right
  · right
    apply constant P pw a₀ ap T θ model μ M μp η H J balance bp l b G' box' s.1 D coords root time pairs
    · rintro _ ⟨z,rfl⟩
      exact (inputs ⟨z.val.val,(mem_filter.mp z.val.property).1⟩).1
    · rintro _ ⟨z,rfl⟩
      exact ⟨z.val.property,(inputs ⟨z.val.val,(mem_filter.mp z.val.property).1⟩).2,z.property.1.1⟩

end
end SquareFreeQuintic
