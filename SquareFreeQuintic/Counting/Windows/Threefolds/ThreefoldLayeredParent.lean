/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
public import SquareFreeQuintic.Counting.Windows.Sections.PairedTimeLayerSection
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLayeredRows

/-! The finite layered rows of the low- and middle-window threefold cut. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Set MvPolynomial OAI.QuarticPowerFree
open scoped NumberField Topology
noncomputable section
universe u

/-- A common degree and scale work along the half-ray for a finite
layered table row, through every actual sample in a good class. -/
theorem threefoldLayeredWindowSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (bound : ℕ) (H J B : ℝ) (hH : 0<H) (hJ : 0<J) (hB : 0<B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) (upper : Bool) (k : Fin 12) :
    let row := threefoldLayeredRow upper k
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Icc (1:ℝ) 1.485,
      pairedImageDegreeCut.{u} T θ 3 bound 2 1 row.leftDegree row.rightDegree η η 0.15605
        row.primeExponent H J B left right I m X := by
  intro row
  have degrees : 0 < row.leftDegree+row.rightDegree := by
    dsimp only [row]
    cases upper <;> fin_cases k <;> decide
  obtain ⟨z0,z1,d0,weights⟩ := threefoldLayeredRowContactWeights upper k
  let orders (j : WindowTimeOrder row.leftDegree row.rightDegree) := row.spatialOrders[j.val]?.getD 0
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice (s := Icc (1:ℝ) 1.485) isCompact_Icc
    (fun (_ : Unit) m X y => pairedImageDegreeCut.{u} T θ 3 bound 2 1 row.leftDegree row.rightDegree
      y y 0.15605 row.primeExponent H J B left right I m X) (by
      intro x _
      let ε : ℝ := 1/100000
      let hi := x+ε
      let lo := x-ε
      have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo,ε]; linarith) (by dsimp [hi,ε]; linarith)
      refine ⟨(),Ioo lo hi,nb,?_⟩
      have cost : (hi+(1/2:ℝ)*(5-2*lo))/5 ≤ 1/2+1/50000 := by dsimp [hi,lo,ε]; linarith
      have cut := pairedTimeLayerWindowSection.{u} T θ model 3 bound 2 1 row.leftDegree row.rightDegree
        (Or.inr rfl) (by decide) (by decide) degrees hi lo (1-(row.timeWeight:ℝ)) 0.15605 row.contactBound
        row.primeExponent H J B (sub_nonneg.mpr z1) (by linarith only [z0]) (by norm_num) d0
        hH hJ hB left right I axis orders (threefoldLayeredRowInterpolation upper k)
        (by simpa only [sub_sub_cancel] using weights)
        (by simpa only [Nat.cast_one,Nat.cast_ofNat] using threefoldLayeredRowBudget upper k _ cost)
      filter_upwards [cut] with m cut
      filter_upwards [cut,eventually_ge_atTop (1:ℝ)] with X current hX y hy
      exact pairedImageDegreeCutMono T θ 3 bound 2 1 row.leftDegree row.rightDegree m hi lo y y
        0.15605 row.primeExponent row.primeExponent H J B X left right I hX hH.le hJ.le hy.2.le hy.1.le le_rfl current)
  filter_upwards [uniform] with m current
  filter_upwards [current] with X actual η mem
  exact actual ⟨η,mem⟩

private theorem layeredPrimeExponentLe (upper : Bool) (k : Fin 12) :
    ((threefoldLayeredRow upper k).primeExponent:ℝ) ≤ (if upper then 0.0652 else 0.06725) := by
  cases upper <;> fin_cases k <;> norm_num [threefoldLayeredRow]

/-- All finite layered rows cut the actual cumulative class at the
three-dimensional budget of the window containing the parent. -/
theorem gridChartThreefoldLayeredDrop {K : Type} [Field K] [NumberField K]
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
      let upper := match row with | .low => false | .middle k => (middleWindowRows k).upper
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      (∃ (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) (k : Fin 12), let r := threefoldLayeredRow upper k
        sectionEquation D I P r.leftDegree r.rightDegree) →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Indices := {I : Fin 4 ↪ Fin 5 // I 0=0}
  have layered (l b : Fin 5) (I : Indices) (upper : Bool) (k : Fin 12) :=
    threefoldLayeredWindowSections T θ model (8*cap) H J balance hp jp bp l b I.val I.property upper k
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr fun I =>
    eventually_all.mpr fun upper => eventually_all.mpr (layered l b I upper)).exists
  refine ⟨3*m,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun l => eventually_all.mpr (fun b =>
    eventually_all.mpr (fun I => eventually_all.mpr (fun upper => eventually_all.mpr (atDegree l b I upper)))))] with X hX cut
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod upper D roots full coords existsRow
  obtain ⟨I,P,k,eqn⟩ := existsRow
  obtain ⟨I',P',axis,eqn',_⟩ := pairedSectionAtAxisZero D I P eqn
  have budget : ((threefoldLayeredRow upper k).primeExponent:ℝ) ≤ windowParentRowExponents row η j 2 := by
    refine (layeredPrimeExponentLe upper k).trans (le_trans ?_ (windowParentThreefoldLowerBound row η j))
    cases row with
    | low => norm_num [upper]
    | middle j => rfl
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim (by omega)
    bad good S subset primes cop ((Real.rpow_le_rpow_of_exponent_le hX budget).trans prod) D coords
    (cut l b (⟨I',axis⟩ : Indices) upper k η (lowMiddleWindowRowRange row range) _ D roots full.1 full.2.1
      δ mixed volume P' eqn')

end
end SquareFreeQuintic
