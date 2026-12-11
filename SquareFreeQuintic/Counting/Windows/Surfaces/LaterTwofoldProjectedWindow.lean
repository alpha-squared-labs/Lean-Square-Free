/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.LaterTwofoldWindow
public import SquareFreeQuintic.Counting.Windows.Fibres.LaterTwofoldFibreParent
public import SquareFreeQuintic.Counting.Trees.Charts.ChartConstantInput
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedTreeCuts
import SquareFreeQuintic.Geometry.Branches.BranchProjectionDimension

/-! The later two-dimensional parent step on the actual refined cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

/-- Both projection types cut the original twofold class. A constant
time is charged directly to the original ordered pairs. -/
theorem gridProjectedLaterTwofoldWindowStep {K : Type} [Field K] [NumberField K]
    (F : IntPoly) (hf : IrreducibleQuintic F) (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap a₀ : ℕ) (μp : 0 < μ) (ap : 0 < a₀) (H J balance : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      ∀ (row : LaterWindowRow) (η : ℝ), η ∈ laterWindowInterval row →
      ∀ M : ℕ, X^(laterWindowGridWidth row) ≤ (M:ℝ) → ∀ (l b : Fin 5) {d r : ℕ}
      (G : GridChartTree (ℕ × ℕ) d) (L : GridChartProjectionCovers G)
      (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      (∀ z : G.box, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (box.sample z).1 = a₀*z.val.1) →
      ∀ (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box)
      (label : gridProjectedLabel G L s.1 u = s.2) (i : ℕ)
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree ≤ G.degree i → gridTreeDegree G i ≤ cap → gridChartStateAt G i u (some s.1,V) →
      affineDimension s.1.1 = 2 → patchDegreeBudget 4 0 4 (32*gridTreeDegree G i) ≤ G.degree i →
      (∀ g : MvPolynomial (Fin 8) ℂ, g.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i s.1) v=g) →
      ∀ bad : ℤ, gridChartGoodAway G u (some s.1,V) bad →
      gridChartProjectedGoodAway G L u (some s.1,V) bad →
      let j := (gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
      let primes := cumulativeBlockPrimes blocks i
      (∀ p ∈ primes, p.Prime) →
      X^(laterWindowExponents row η j 1) ≤ ((∏ p ∈ primes.filter (fun p : ℕ => ¬(p:ℤ) ∣ bad),p:ℕ):ℝ) →
      let G' := gridProjectedNodeBox G L s
      let u' : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
      let pairs : Set (ℕ × ℕ) := Set.range (fun z : GridChartClass G' u' i s.1 blocks => z.val.val)
      gridProjectedStrictChild G L s u i V blocks ∨ (pairs.Finite ∧ pairs.ncard ≤ 6) := by
  classical
  obtain ⟨fullDegree,full⟩ := gridChartLaterTwofoldFullDrop T θ model μ cap H J balance hH hJ bp
  obtain ⟨fibreDegree,fibre⟩ := gridProjectedLaterTwofoldFibreDrop T θ model μ cap H J balance hH hJ bp
  refine ⟨max (max 3 cap) (max fullDegree fibreDegree),?_⟩
  filter_upwards [full,fibre,gridChartConstantInputPairs F hf] with X atFull atFibre constant
  intro P hp row η window M mesh l b d r G L box inputs s prime u label i V blocks room top state dim strata
    span bad good goodProjection j primes primeMembers product G' u' pairs
  let localBox := gridProjectedBalancedBox T G L s box
  have fits : max 3 (gridTreeDegree G i) ≤ G.degree i := (max_le_max le_rfl top).trans ((le_max_left ..).trans room)
  rcases gridChartResolveBalancedParent f hf' model μp bp localBox u' i s.1 V blocks state fits span with
    strict | ⟨D,_,roots,⟨coords⟩⟩
  · exact Or.inl (gridProjectedStrictChildOfNodeBox G L s u label i V blocks state strict)
  have root (k : Fin 5) : D.θ k = T.σ k (θ:K) := congrFun roots k
  by_cases time : Transcendental ℂ D.n
  · left
    have trdeg : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ s.1.1)) = (1+1:ℕ) :=
      (gridParentDimension s.1.1).trans (congrArg Nat.cast dim)
    have fibreCut (right : Bool) (proj : Algebra.trdeg ℂ (blockField (if right then D.b else D.a)) = 1) :
        gridProjectedStrictChild G L s u i V blocks := by
      let ambientCoords : GridChartBranchCoordinates T G s.1 l b D :=
        ⟨coords.leftScale,coords.rightScale,coords.leftNonzero,coords.rightNonzero,coords.left,coords.right⟩
      exact atFibre G L s u label i V blocks state box row window mesh dim top (by omega) strata span
        bad good goodProjection primeMembers product D root ambientCoords right proj
    rcases branchProjectionRankCases D 1 trdeg time with full | left | right
    · apply gridProjectedStrictChildOfNodeBox G L s u label i V blocks state
      let S := primes.filter (fun p : ℕ => ¬(p:ℤ) ∣ bad)
      have roomFull : fullDegree ≤ G'.degree i := (le_max_left fullDegree fibreDegree).trans ((le_max_right ..).trans room)
      exact atFull row η window M mesh l b G' localBox i u' s.1 V blocks roomFull top state dim span
        bad good S (filter_subset _ _) (fun p h => primeMembers p (mem_filter.mp h).1)
        (fun p h => (mem_filter.mp h).2) product D root full coords
    · exact fibreCut false left
    · exact fibreCut true right
  · right
    apply constant P hp a₀ ap T θ model μ M μp η H J balance bp l b G' localBox s.1 D coords root time pairs
    · rintro _ ⟨z,rfl⟩
      exact (inputs ⟨z.val.val,(mem_filter.mp z.val.property).1⟩).1
    · rintro _ ⟨z,rfl⟩
      exact ⟨z.val.property,(inputs ⟨z.val.val,(mem_filter.mp z.val.property).1⟩).2,z.property.1.1⟩

end
end SquareFreeQuintic
