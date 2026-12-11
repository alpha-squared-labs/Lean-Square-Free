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
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldLargeBudget
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree

/-! Large-bidegree threefold cuts on the actual counting tree. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Set MvPolynomial OAI.QuarticPowerFree
open scoped NumberField Topology
noncomputable section
universe u

/-- A common degree and starting scale work on the half or
three-fifths ray chosen. The height margin permits a finite
neighborhood cover even at the lower endpoint of the upper interval. -/
theorem threefoldLargeWindowSections {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (bound : ℕ) (H J B : ℝ) (hH : 0<H) (hJ : 0<J) (hB : 0<B)
    (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0=0) (upper : Bool) (l s : ℕ)
    (high : threefoldLargeBidegree l s) :
    let long := threefoldLargeUsesThreeFifths upper l s
    let a : ℕ := if long then 5 else 2
    let b : ℕ := if long then 3 else 1
    let ρ : ℝ := threefoldLargePrimeCutoff upper
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Icc (if upper then (1.33:ℝ) else 1) 1.485,
      pairedImageDegreeCut.{u} T θ 3 bound a b l s η η 0.15605 ρ H J B left right I m X := by
  intro long a b ρ
  let interval : Set ℝ := Icc (if upper then 1.33 else 1) 1.485
  let t : ℝ := (b:ℝ)/a
  let D := (threefoldLargeContactDegree l s:ℝ)*0.15605
  have bounds : (s=1 ∧ 7 ≤ l) ∨ (2 ≤ s ∧ 6 ≤ l+s) := by
    unfold threefoldLargeBidegree at high
    rcases high with caseOne | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩
    · exact Or.inl caseOne
    all_goals exact Or.inr ⟨by omega,by omega⟩
  have degrees : 0<l+s := by rcases bounds with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have hD : 0<D := by
    have order : 0<threefoldLargeContactDegree l s := by
      unfold threefoldLargeContactDegree
      rcases bounds with ⟨one,large⟩|⟨right,total⟩
      · simp [one]; omega
      · have ne : s ≠ 1 := by omega
        simp [ne]; omega
    exact mul_pos (by exact_mod_cast order) (by norm_num)
  have ray : t = (if long then 3/5 else 1/2) := by cases h : long <;> norm_num [t,a,b,h]
  have ha : 0<a := by cases h : long <;> norm_num [a,h]
  have hb : 0<b := by cases h : long <;> norm_num [b,h]
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice (s := interval) isCompact_Icc
    (fun (_ : Unit) m X y => pairedImageDegreeCut.{u} T θ 3 bound a b l s y y 0.15605 ρ H J B left right I m X) (by
      intro x range
      let ε : ℝ := 1/100000
      let hi := x+ε
      let lo := x-ε
      have nb : Ioo lo hi ∈ 𝓝 x := Ioo_mem_nhds (by dsimp [lo,ε]; linarith) (by dsimp [hi,ε]; linarith)
      refine ⟨(),Ioo lo hi,nb,?_⟩
      have cost : (hi+t*(5-2*lo))/5 ≤ (threefoldLargeHeightCap long:ℝ) := by
        rw [ray]
        cases hx : long
        · norm_num [hx,threefoldLargeHeightCap,hi,lo,ε]
          linarith
        · have longEq : threefoldLargeUsesThreeFifths upper l s = true := hx
          have upperEq : upper = true := (Bool.and_eq_true_iff.mp longEq).1
          have start : (1.33:ℝ) ≤ x := by simpa [interval,upperEq] using range.1
          norm_num [hx,threefoldLargeHeightCap,hi,lo,ε]
          linarith only [start]
      have strict : jointThreshold 3 (pairedVolume 3 l s 1 t) ((hi+t*(5-2*lo))/5) 0
          (filtrationMean (pairedVolume 3 l s) t) 0.15605 D < ρ := by
        simpa only [ray] using threefoldLargeWindowBudget upper l s high ((hi+t*(5-2*lo))/5)
          (filtrationMean (pairedVolume 3 l s) t) cost
      have cut := pairedTimeLayerWindowSectionOfInterpolation.{u} T θ model 3 bound a b l s (Or.inr rfl) ha hb
        degrees hi lo 0 0.15605 D ρ H J B le_rfl zero_lt_one (by norm_num) hD hH hJ hB left right I axis
        (threefoldLargeLayerDegree l s)
        (fun k => Or.inr (threefoldLargeLayerInterpolation l s (by
          intro one
          rcases bounds with ⟨_,large⟩|⟨right,_⟩
          · exact large
          · omega) k))
        (fun k => by simpa only [sub_zero,mul_one] using threefoldLargeLayerWeight l s bounds k) strict
      filter_upwards [cut] with m cut
      filter_upwards [cut,eventually_ge_atTop (1:ℝ)] with X current hX y hy
      exact pairedImageDegreeCutMono T θ 3 bound a b l s m hi lo y y 0.15605 ρ ρ H J B X left right I
        hX hH.le hJ.le hy.2.le hy.1.le le_rfl current)
  filter_upwards [uniform] with m current
  filter_upwards [current] with X actual η mem
  exact actual ⟨η,mem⟩

/-- Each high-bidegree threefold row cuts the actual cumulative class.
The finite menu comes from the degree of the current parent, so the
section degree and initial scale are independent of the moving branch. -/
theorem gridChartThreefoldLargeDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (l b : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j 2) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → fullProjections D 3 → GridChartBranchCoordinates T G C l b D →
      (∃ (I : Fin 4 ↪ Fin 5) (P : BiPoly 4) (a b : ℕ),
        sectionEquation D I P a b ∧ threefoldLargeBidegree a b) →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Indices := {I : Fin 4 ↪ Fin 5 // I 0=0}
  let Degrees := {v : Fin (8*cap+1) × Fin (8*cap+1) // threefoldLargeBidegree v.1.val v.2.val}
  let _ : Fintype Degrees := Fintype.ofFinite _
  have high (l b : Fin 5) (I : Indices) (upper : Bool) (v : Degrees) :=
    threefoldLargeWindowSections T θ model (8*cap) H J balance hp jp bp l b I.val I.property upper
      v.val.1.val v.val.2.val v.property
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun l => eventually_all.mpr fun b => eventually_all.mpr fun I =>
    eventually_all.mpr fun upper => eventually_all.mpr (high l b I upper)).exists
  refine ⟨8*m,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun l => eventually_all.mpr (fun b =>
    eventually_all.mpr (fun I => eventually_all.mpr (fun upper => eventually_all.mpr (atDegree l b I upper)))))] with X hX cut
  intro η j row range M mesh l b ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots full coords existsRow
  let upper := match row with | .low => false | .middle k => (middleWindowRows k).upper
  obtain ⟨I,P,a,s,eqn,higher⟩ := existsRow
  obtain ⟨I',P',axis,eqn',_⟩ := pairedSectionAtAxisZero D I P eqn
  have budget : (threefoldLargePrimeCutoff upper:ℝ) ≤ windowParentRowExponents row η j 2 := by
    refine le_trans ?_ (windowParentThreefoldLowerBound row η j)
    cases row with
    | low => norm_num [upper,threefoldLargePrimeCutoff]
    | middle j =>
      change (threefoldLargePrimeCutoff (middleWindowRows j).upper:ℝ) ≤ 
        (if (middleWindowRows j).upper then 0.0652 else 0.06725)
      cases h : (middleWindowRows j).upper <;> norm_num [threefoldLargePrimeCutoff,h]
  have interval : η ∈ Icc (if upper then (1.33:ℝ) else 1) 1.485 := by
    by_cases h : upper=true
    · cases row with
      | low => exact (Bool.false_ne_true h).elim
      | middle j => simpa only [← show upper=(middleWindowRows j).upper from rfl,h,ite_true] using middleWindowRowSide j range
    · simpa only [ite_eq_right h] using lowMiddleWindowRowRange row range
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have volume : mixedVolume 3 δ 1 1 ≤ ((8*cap:ℕ):ℝ) := by simpa using vol
  obtain ⟨ha,hs⟩ := pairedEquationDegreeBounds D (Or.inr rfl) I' full.1 full.2.1 mixed eqn' volume
  let v : Degrees := ⟨(⟨a,by omega⟩,⟨s,by omega⟩),higher⟩
  let A : ℕ := if threefoldLargeUsesThreeFifths upper a s then 5 else 2
  let B : ℕ := if threefoldLargeUsesThreeFifths upper a s then 3 else 1
  have size : A+B ≤ 8 := by cases h : threefoldLargeUsesThreeFifths upper a s <;> norm_num [A,B,h]
  have fits : m*A+m*B ≤ G.degree i := by
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left m size).trans (by simpa [Nat.mul_comm] using room)
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim fits
    bad good S subset primes cop ((Real.rpow_le_rpow_of_exponent_le hX budget).trans prod) D coords
    (cut l b (⟨I',axis⟩ : Indices) upper v η interval _ D roots full.1 full.2.1 δ mixed volume P' eqn')

end
end SquareFreeQuintic
