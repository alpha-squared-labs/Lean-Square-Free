/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceSample
public import SquareFreeQuintic.Counting.Windows.Surfaces.ShortLatticeMenuWindow
public import SquareFreeQuintic.Counting.Windows.Surfaces.SurfaceShortLatticeBudget

/-! The tilted short-lattice determinant on a moving two-dimensional parent. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

structure GridChartShortLatticeSurfaceCase {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H balance : ℝ)
    (row : LowMiddleWindowRow) (X : ℝ) where
  ι : Type
  d : ℕ
  r : ℕ
  M : ℕ
  mesh : 0 < M
  η : ℝ
  window : windowParentRowContains row η
  l : Fin 5
  b : Fin 5
  tree : GridChartTree ι d
  box : GridChartBalancedBox T tree θ μ M X η H H balance l b
  stage : ℕ
  centre : tree.box
  parent : GridChartPiece
  [prime : parent.1.IsPrime]
  V : Submodule ℂ (Fin d → ℂ)
  blocks : Fin r → Finset ℕ
  state : gridChartStateAt tree stage centre (some parent,V)
  dimension : affineDimension parent.1 = 2
  degreeBound : affineDegree parent.1 ≤ cap
  spanColumns : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ tree.degree stage →
    ∃ v, Fintype.linearCombination ℂ (tree.columns stage parent) v = P
  bad : ℤ
  good : gridChartGoodAway tree centre (some parent,V) bad
  primes : Finset ℕ
  subset : primes ⊆ cumulativeBlockPrimes blocks stage
  primeMembers : ∀ p ∈ primes, p.Prime
  avoids : ∀ p ∈ primes, ¬(p:ℤ) ∣ bad
  product : let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2:ℝ)*0.00001
    X^(windowParentRowExponents row η j 1) ≤ ((∏ p ∈ primes,p:ℕ):ℝ)
  branch : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ parent.1))
  coordinates : GridChartBranchCoordinates T tree parent l b branch
  profile : ℕ → ℕ
  mixed : MixedDegrees branch 2 profile
  volume : 0 < mixedVolume 2 profile 1 1
  budget : ShortLatticeSurfaceRowBudget row profile

private theorem surfaceStageContinuous (row : LowMiddleWindowRow) :
    Continuous (fun p : ℝ × ℝ => windowParentRowExponents row p.1 p.2 1) := by
  cases row with
  | low =>
    change Continuous (fun p : ℝ × ℝ => 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (p.1-1.16) 0+p.2)
    fun_prop
  | middle i =>
    change Continuous (fun p : ℝ × ℝ => middleSurfaceExponent (middleWindowRows i).tSurface p.1+p.2)
    unfold middleSurfaceExponent middleTiltedCost shortLatticeThreshold leftWindowGridWeight
    fun_prop

private theorem surfaceWindowCompact (row : LowMiddleWindowRow) :
    IsCompact {η : ℝ | windowParentRowContains row η} := by
  cases row <;> exact isCompact_Icc

private theorem surfaceRowBudgetCongr (row : LowMiddleWindowRow) {d e : ℕ → ℕ}
    (same : mixedVolume 2 d = mixedVolume 2 e) :
    ShortLatticeSurfaceRowBudget row d ↔ ShortLatticeSurfaceRowBudget row e := by
  simp only [ShortLatticeSurfaceRowBudget,shortLatticeThreshold,same]

set_option maxHeartbeats 1800000 in
private theorem gridChartShortLatticeSurfaceSequenceDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H balance : ℝ)
    (hp : 0 < H) (bp : 0 < balance) (row : LowMiddleWindowRow)
    (X : ℕ → ℝ) (p : ∀ n, GridChartShortLatticeSurfaceCase T θ μ cap H balance row (X n))
    (large : ∀ n : ℕ, (n:ℝ)+2 ≤ X n) (room : ∀ n, n ≤ (p n).tree.degree (p n).stage) :
    ∃ n, gridChartStrictChild (p n).tree (p n).centre (p n).stage (p n).parent (p n).V (p n).blocks := by
  classical
  have scale : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (large n))
      tendsto_natCast_atTop_atTop
  let _ : ∀ n, (p n).parent.1.IsPrime := fun n => (p n).prime
  let F n := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ (p n).parent.1)
  let D (n : ℕ) : Branch (F n) := (p n).branch
  have dim (n : ℕ) : Algebra.trdeg ℂ (F n) = 2 :=
    (gridParentDimension (p n).parent.1).trans (congrArg Nat.cast (p n).dimension)
  let Profile := Fin 3 → Fin (4*cap+1)
  let profile (v : Profile) (i : ℕ) : ℕ := if h : i < 3 then (v ⟨i,h⟩).val else 0
  have volumeCap (n) : mixedVolume 2 (p n).profile 1 1 ≤ ((4*cap:ℕ):ℝ) :=
    gridChartBranchVolumeBound (p n).parent (D n) (p n).coordinates (p n).dimension (p n).degreeBound (p n).mixed
  let code (n : ℕ) (i : Fin 3) : Fin (4*cap+1) :=
    ⟨(p n).profile i,Nat.lt_succ_of_le (mixedDegreeCoefficientBound (volumeCap n) i)⟩
  have profileEq (n : ℕ) : mixedVolume 2 (profile (code n)) = mixedVolume 2 (p n).profile := by
    funext a b
    unfold mixedVolume
    refine sum_congr rfl (fun i hi => ?_)
    simp only [profile,dite_eq_left (mem_range.mp hi),code]
  obtain ⟨v,frequency⟩ := frequently_exists.mp (Frequently.of_forall (fun n => ⟨code n,rfl⟩) :
    ∃ᶠ n in atTop, ∃ v : Profile, code n = v)
  obtain ⟨a,incr,fixed⟩ := extraction_of_frequently_atTop frequency
  let d := profile v
  have same (n : ℕ) : mixedVolume 2 d = mixedVolume 2 (p (a n)).profile := by
    simpa only [d,fixed n] using profileEq (a n)
  have mixed (n : ℕ) : MixedDegrees (D (a n)) 2 d := by
    intro l b lp bp
    rw [same n]
    exact (p (a n)).mixed l b lp bp
  have volume : 0 < mixedVolume 2 d 1 1 := by rw [same 0]; exact (p (a 0)).volume
  have budget := (surfaceRowBudgetCongr row (same 0)).mpr (p (a 0)).budget
  let j (n : ℕ) := (gridLayerIndex (p n).M (X n) (4*0.15605) 0.00001
    (p n).box.cells.1 (p n).box.cells.2:ℝ)*0.00001
  have layer (n : ℕ) : j n ∈ Set.Icc (0:ℝ) 1 := by
    have big : 1 < X n := by linarith only [large n, Nat.cast_nonneg (α := ℝ) n]
    have bound := (gridLayerIndex_spec (p n).M big (by norm_num : (0:ℝ) ≤ 4*0.15605)
      (by norm_num : 0 < (0.00001:ℝ)) (p n).box.cells.1 (p n).box.cells.2).1
    have upper := (Nat.cast_le.mpr bound).trans (Nat.floor_le (by norm_num : (0:ℝ) ≤ ((4*0.15605)/5)/0.00001))
    exact ⟨by dsimp [j]; positivity,by dsimp only [j]; linarith only [upper]⟩
  let S : Set ℝ := {η | windowParentRowContains row η}
  have compact : IsCompact S := surfaceWindowCompact row
  let x (n : ℕ) := ((p (a n)).η,j (a n))
  obtain ⟨c,hc,k,hk,conv⟩ := (compact.prod (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1))).tendsto_subseq
    (show ∀ n, x n ∈ S ×ˢ Set.Icc (0:ℝ) 1 from fun n => ⟨(p (a n)).window,layer _⟩)
  obtain ⟨A,B,L,cutoff,menus,lives,continuous,strict,menuBound,select⟩ :=
    surfaceShortLatticeMenus (D (a 0)) (dim _) (mixed 0) volume row budget c hc.1 hc.2.1
  have near := (continuous.continuousAt.tendsto.comp conv).eventually_lt
    ((surfaceStageContinuous row).continuousAt.tendsto.comp conv) strict
  let rows (e : Fin L → ↥(filteredSectionMenu 5 A B)) (i : Fin L) := (e i).val
  have all := shortLatticeWindowCutOfMenus.{0,0} T θ μ H hp menus (fun _ => A) (fun _ => B) (fun _ => L)
    rows (fun e i => (e i).property) (fun _ => lives) S cutoff (fun e he => by
      obtain ⟨δ,pos,estimate⟩ := menuBound e he
      exact ⟨δ,pos,fun η _ j hj => estimate η j hj⟩)
  have idx : Tendsto (a ∘ k) atTop atTop := (incr.comp hk).tendsto_atTop
  obtain ⟨i,cut,bigDegree,nearby⟩ :=
    (((scale.comp idx).eventually all).and ((idx.eventually (eventually_ge_atTop (A+B))).and near)).exists
  let m := a (k i)
  let q := p m
  let Z := GridChartClass q.tree q.centre q.stage q.parent q.blocks
  let N := Fintype.card Z
  let enum : Fin N ≃ Z := (Fintype.equivFin Z).symm
  let pts (k : Fin N) : q.tree.box := (enum k).val
  let base := q.tree.dir q.centre
  let dirs (k : Fin N) := q.tree.dir (pts k)
  have picked := gridChartClassGoodResidues (s := 2) (N := N)
    q.tree q.centre q.stage q.parent q.V q.blocks q.state q.dimension (fun k => enum k)
    q.bad q.good q.primes q.subset q.primeMembers q.avoids
  have sameClass : ∀ k, pairedResidueClass q.primes base (dirs k) := picked.1
  have regular : ∀ v, ∀ hv : v ∈ q.primes, letI : Fact v.Prime := ⟨q.primeMembers v hv⟩
      goodGridResidue (r := 2) (k := 6) v base dirs := picked.2
  let ρ := windowParentRowExponents row q.η (j m) 1
  have threshold : cutoff q.η (j m) ≤ ρ := nearby.le
  have chooseColumns := select (F m) q.branch (dim m) (mixed (k i))
  obtain ⟨e,_,P,degree,proper,zero⟩ := cut q.η q.window q.M q.mesh q.l q.b q.box.cells.1 q.box.cells.2
    ρ threshold q.primes q.primeMembers q.product (N := N) base dirs sameClass regular
    (fun k => (q.box.content (pts k)).1) (fun k => (q.box.content (pts k)).2)
    (fun k => (q.box.sample (pts k)).1) (fun k => (q.box.sample (pts k)).2.1) (fun k => (q.box.sample (pts k)).2.2)
    (fun k => gridChartBalancedIncidence q.box bp (pts k)) (fun k => q.box.label (pts k))
    (fun k => q.box.leftRep (pts k)) (fun k => q.box.rightRep (pts k)) (fun k => q.box.height (pts k))
    (F m) q.branch chooseColumns
  refine ⟨m,?_⟩
  apply gridChartCumulativeSectionDrop q.box bp q.centre q.stage q.parent q.V q.blocks
    q.state q.spanColumns q.branch q.coordinates P degree (bigDegree.trans (room m)) proper
  intro z
  simpa only [pts,enum.apply_symm_apply] using zero (enum.symm z)

set_option maxHeartbeats 1800000 in
/-- A single degree and starting scale suffice for the entire window row,
using the original short coordinates and the cumulative good prime product. -/
theorem gridChartShortLatticeSurfaceDropAt {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H balance : ℝ)
    (hp : 0 < H) (bp : 0 < balance) (row : LowMiddleWindowRow) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ p : GridChartShortLatticeSurfaceCase T θ μ cap H balance row X,
        degree ≤ p.tree.degree p.stage → gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  classical
  let Case (X : ℝ) := GridChartShortLatticeSurfaceCase T θ μ cap H balance row X
  by_contra no
  have counterexample (n : ℕ) : ∃ (X : ℝ), (n:ℝ)+2 ≤ X ∧ ∃ p : Case X,
      n ≤ p.tree.degree p.stage ∧ ¬gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
    have bad : ∃ᶠ X : ℝ in atTop, ∃ p : Case X, n ≤ p.tree.degree p.stage ∧
        ¬gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks :=
      (not_eventually.mp (fun h => no ⟨n,h⟩)).mono (fun X failure => by push Not at failure; exact failure)
    exact frequently_atTop.mp bad _
  choose X large p room stuck using counterexample
  obtain ⟨m,cut⟩ := gridChartShortLatticeSurfaceSequenceDrop T θ μ cap H balance hp bp row X p large room
  exact stuck m cut

end
end SquareFreeQuintic
