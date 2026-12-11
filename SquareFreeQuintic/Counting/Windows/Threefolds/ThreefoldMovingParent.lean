/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut

/-! The moving-ray threefold cuts in the actual counting tree. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The `(3,1)` threefold and the upper middle-window birational `(2,1)`
threefold give actual child cuts. The menu of rays and the common degree
and starting scale precede the choices of parent and good residues. -/
theorem gridChartThreefoldMovingDrop {K : Type} [Field K] [NumberField K]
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
      (∃ (I : Fin 4 ↪ Fin 5) (P : BiPoly 4), sectionEquation D I P 3 1 ∨
        ((match row with | .low => False | .middle k => (middleWindowRows k).upper=true) ∧
          birationalSection D I P 2 1)) →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Indices := {I : Fin 4 ↪ Fin 5 // I 0=0}
  choose ray low using fun (l b : Fin 5) (I : Indices) =>
    cubicWindowLowUniform T θ model (8*cap) H J balance hp jp bp l b I.val I.property
  have middle (l b : Fin 5) (I : Indices) (upper : Bool) :=
    cubicWindowMiddleUniform T θ model (8*cap) upper H J balance hp jp bp l b I.val I.property
  have quadratic (l b : Fin 5) (I : Indices) :=
    quadraticWindowMiddleUniform T θ model (8*cap) H J balance hp jp bp l b I.val I.property
  obtain ⟨m,atLow,atMid,atQuad⟩ :=
    ((eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr (low l b)).and
      ((eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr fun I => eventually_all.mpr (middle l b I)).and
        (eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr (quadratic l b)))).exists
  refine ⟨m*17,?_⟩
  filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (fun b => eventually_all.mpr (atLow l b))),
    eventually_all.mpr (fun l => eventually_all.mpr (fun b => eventually_all.mpr (fun I => eventually_all.mpr (atMid l b I)))),
    eventually_all.mpr (fun l => eventually_all.mpr (fun b => eventually_all.mpr (atQuad l b)))] with X low middle quad
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots full coords existsRow
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  have useSection {a b' : ℕ} (small : a+b'≤17)
      (cut : pairedClassSampleSection T θ D 3 a b' m η η 0.15605 (windowParentRowExponents row η j 2) H J balance X l b) :=
    gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim
      (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left m small).trans room)
      bad good S subset primes cop prod D coords cut
  obtain ⟨I,P,selected⟩ := existsRow
  rcases selected with cubic | ⟨upper,bir⟩
  · obtain ⟨I',P',axis,section',_⟩ := pairedSectionAtAxisZero D I P cubic
    let t : Indices := ⟨I',axis⟩
    cases row with
    | low =>
      let y : Set.Icc (1:ℝ) 1.2501 := ⟨η,range⟩
      have small : (ray l b t y).val.1+(ray l b t y).val.2 ≤ 17 := by
        rcases (ray l b t y).property with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
      exact useSection small (low l b t y _ D roots full.1 full.2.1 δ mixed volume P' section')
    | middle k =>
      let upper := (middleWindowRows k).upper
      let y : ↥(if upper then Set.Icc (1.33:ℝ) 1.485 else Set.Icc (1.2501:ℝ) 1.33) := ⟨η,middleWindowRowSide k range⟩
      have small : (if upper then 10 else 5)+(if upper then 7 else 3) ≤ (17:ℕ) := by
        cases h : upper <;> decide
      exact useSection small (middle l b t upper y _ D roots full.1 full.2.1 δ mixed volume P' section')
  · cases row with
    | low => exact False.elim upper
    | middle k =>
      obtain ⟨I',P',axis,section',rank⟩ := pairedSectionAtAxisZero D I P bir.1
      have top := IntermediateField.finrank_eq_one_iff_eq_top.mp
        (rank.trans (IntermediateField.finrank_eq_one_iff_eq_top.mpr bir.2))
      have chosen : (middleWindowRows k).upper = true := upper
      have interval : η ∈ Set.Icc (1.33:ℝ) 1.485 := by simpa only [chosen,ite_true] using middleWindowRowSide k range
      apply useSection (show 5+3 ≤ (17:ℕ) by decide)
      simpa only [windowParentRowExponents,show middleWindowLayerExponents (middleWindowRows k) η j 2 =
        middleThreefoldExponent (middleWindowRows k).upper η from rfl,chosen] using
        quad l b (⟨I',axis⟩ : Indices) η interval _ D roots full δ mixed volume P' ⟨section',top⟩

end
end SquareFreeQuintic
