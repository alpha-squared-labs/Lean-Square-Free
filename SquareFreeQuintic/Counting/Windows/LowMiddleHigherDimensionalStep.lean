/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldWindowParent
public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldWindowParent
public import SquareFreeQuintic.Counting.Windows.Fivefolds.AmbientWindowParent
public import SquareFreeQuintic.Counting.Trees.Charts.ChartConstantInput

/-! The low and middle counting-tree step in dimensions three through five. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A cumulative class in dimension three through five either gives an
actual child of smaller dimension or is covered by the constant-input
count. The latter is charged to the original ordered pairs. -/
theorem gridChartHighWindowStep {K : Type} [Field K] [NumberField K]
    (F : IntPoly) (hf : IrreducibleQuintic F) (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hf' : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap a₀ : ℕ) (μp : 0 < μ) (ap : 0 < a₀) (H J balance : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {d r : ℕ} (G : GridChartTree (ℕ × ℕ) d) (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      (∀ z : G.box, z.val ∈ divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P) ∧
        (box.sample z).1 = a₀*z.val.1) →
      ∀ (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime]
        (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      degree ≤ G.degree i → gridTreeDegree G i ≤ cap → gridChartStateAt G i u (some C,V) →
      ∀ (s : Fin 5), 2 ≤ s.val → affineDimension C.1=s.val+1 →
      (∀ g : MvPolynomial (Fin 8) ℂ, g.totalDegree ≤ G.degree i →
        ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=g) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j s) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      let A : Set (ℕ × ℕ) := Set.range (fun z : GridChartClass G u i C blocks => z.val.val)
      gridChartStrictChild G u i C V blocks ∨ (A.Finite ∧ A.ncard ≤ 6) := by
  obtain ⟨threeDegree,three⟩ := gridChartThreefoldDrop T θ model μ cap H J balance hH hJ bp
  obtain ⟨fourDegree,four⟩ := gridChartFourfoldDrop T θ model μ cap H J balance hH hJ bp
  obtain ⟨fiveDegree,five⟩ := gridChartFivefoldDrop T θ model μ H J balance hH hJ bp
  refine ⟨max (max 3 cap) (max threeDegree (max fourDegree fiveDegree)),?_⟩
  filter_upwards [three,four,five,gridChartConstantInputPairs F hf] with X atThree atFour atFive constant
  intro P hp η j row window M mesh l b d r G box inputs i u C prime V blocks room top state s hs dim span
    bad good S sub primes avoids product A
  have fits : max 3 (gridTreeDegree G i) ≤ G.degree i := (max_le_max le_rfl top).trans ((le_max_left ..).trans room)
  rcases gridChartResolveBalancedParent f hf' model μp bp box u i C V blocks state fits span with
    strict | ⟨D,_,roots,⟨coords⟩⟩
  · exact Or.inl strict
  have root (k : Fin 5) : D.θ k = T.σ k (θ:K) := congrFun roots k
  by_cases time : Transcendental ℂ D.n
  · left
    have values : s = 2 ∨ s = 3 ∨ s = 4 := by
      have : s.val = 2 ∨ s.val = 3 ∨ s.val = 4 := by omega
      simpa [←Fin.val_inj,Fin.val_ofNat] using this
    rcases values with rfl | rfl | rfl
    · exact atThree η j row window M mesh l b G box i u C V blocks (by omega) top state dim span
        bad good S sub primes avoids product D root time coords
    · exact atFour η j row M mesh l b G box i u C V blocks (by omega) top state dim span
        bad good S sub primes avoids product D root coords
    · exact atFive η j row window M mesh l b G box i u C V blocks (by omega) state dim span
        bad good S sub primes avoids product D root coords
  · right
    apply constant P hp a₀ ap T θ model μ M μp η H J balance bp l b G box C D coords root time A
    · rintro _ ⟨z,rfl⟩
      exact (inputs z.val).1
    · rintro _ ⟨z,rfl⟩
      exact ⟨z.val.property,(inputs z.val).2,z.property.1.1⟩

end
end SquareFreeQuintic
