/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldFixedWindow

/-! Half-ray sections through the actual three-dimensional parent class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The `(1,s)` rows up to `s = 4`, both `(4,1)` rows and the
half-ray `(2,1)` rows cut the actual cumulative class. The
degree and scale are uniform over the axes, windows and parents. -/
theorem gridChartThreefoldFixedDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree≤G.degree i → gridTreeDegree G i≤cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree≤G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      (∃ (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) (a b' : ℕ), sectionEquation D I P a b' ∧
        threefoldFixedWindowRow a b' (pairedField D I=⊤) (windowParentRowExponents row η j 2)) →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Indices := {I : Fin 4 ↪ Fin 5 // I 0=0}
  have fixed (l b : Fin 5) (I : Indices) :=
    threefoldFixedWindowSections T θ model (8*cap) H J balance hp jp bp l b I.val I.property
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr (fixed l b)).exists
  refine ⟨3*m+2,?_⟩
  filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (fun b => eventually_all.mpr (atDegree l b)))] with X cut
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots full coords existsRow
  let ρ := windowParentRowExponents row η j 2
  have budget : 0.0652 ≤ ρ := by
    refine le_trans ?_ (windowParentThreefoldLowerBound row η j)
    cases row with
    | low => norm_num
    | middle k => change 0.0652 ≤ (if (middleWindowRows k).upper then (0.0652:ℝ) else 0.06725); split <;> norm_num
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  obtain ⟨I,P,a,b',eqn,selected⟩ := existsRow
  obtain ⟨I',P',axis,eqn',rank⟩ := pairedSectionAtAxisZero D I P eqn
  have sameTop : (pairedField D I'=⊤) ↔ (pairedField D I=⊤) := by
    simp only [← IntermediateField.finrank_eq_one_iff_eq_top,rank]
  have row' : threefoldFixedWindowRow a b' (pairedField D I'=⊤) ρ := by rw [sameTop]; exact selected
  obtain ⟨e,small,section'⟩ := cut l b (⟨I',axis⟩ : Indices) η (lowMiddleWindowRowRange row range)
    ρ budget _ D roots full δ mixed volume P' a b' eqn' row'
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim
    (by simpa only [Nat.one_mul] using (show (m*2+e)+(m+e) ≤ G.degree i by omega))
    bad good S subset primes cop prod D coords section'

end
end SquareFreeQuintic
