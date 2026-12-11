/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedShortCut
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedStageCount
public import SquareFreeQuintic.Counting.Grids.ReducedIntegralGrid
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Counting.Trees.PatchPrimeBlocks

/-! Use the actual short grid heights and cumulative primes in the base-space cut. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

/-- The chosen obstruction of the exact refined state supplies the
good-prime product in the original cumulative class. -/
theorem gridProjectedStageGoodProduct {ι : Type} {d r : ℕ} (T : GridChartTree ι d)
    (L : GridChartProjectionCovers T) (start : T.box → GridPatchState ℂ GridProjectedNode d)
    (root : ∀ u : T.box, gridProjectedStateAt T L 0 u (start u))
    (minor : T.box → GridPatchState ℂ GridProjectedNode d → ℤ) (A : Fin r → Finset ℕ) (u : T.box)
    (X ζ γ κ : ℝ) (hX : 1 ≤ X) (hζ : 0 ≤ ζ) (hγ : 0 < γ) (hκ : 0 ≤ κ) (κle : κ ≤ 1)
    (a ρ : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) (loss : κ*((∑ j, a j)+r*γ) ≤ γ/2)
    (width : ∀ j, a j+γ ≤ ζ*(A j).card) (disj : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (large : ∀ j p, p ∈ A j → X^ζ ≤ (p : ℝ))
    (target : ∀ i, ρ i ≤ ∑ j ∈ univ.filter (fun j : Fin r => j.val ≤ i.val), a j)
    (reg : ∀ j, (((A j).filter (fun p : ℕ => (p : ℤ) ∣
        ((patchBlockPath (gridProjectedTreePlan T L) start A u).map (minor u)).prod)).card : ℝ) ≤ κ*(A j).card)
    (i : Fin r) :
    let state := gridProjectedStageState T L start A i.val u
    X^(ρ i+γ/2) ≤
      (↑(∏ p ∈ (cumulativeBlockPrimes A i.val).filter (fun p : ℕ => ¬ (p : ℤ) ∣ minor u state), p) : ℝ) := by
  intro state
  have mem := (gridProjectedStageSpec T L start root A i.val (Nat.le_of_lt i.isLt) u).2
  simpa only [Nat.cast_prod] using patchStageGoodProduct (gridProjectedTreePlan T L) start minor A u
    X ζ γ κ hX hζ hγ hκ κle a ρ ha loss width disj large target reg i state mem (minor u state) dvd_rfl

/-- A common large-degree cutoff for the curve and surface bases of the
low and middle rows. The single-block threshold leaves the indicated
strict margin at every occupied grid layer. -/
theorem gridProjectedLowMiddleBaseThreshold (row : LowMiddleWindowRow) {η X : ℝ}
    (window : windowParentRowContains row η) (x1 : 1 < X) (M : ℕ) (c d : Fin 4 → ℤ)
    (k e : ℕ) (kp : 0 < k) (k2 : k ≤ 2) (large : 256 ≤ e) :
    let j := (gridLayerIndex M X (4*0.15605) 0.00001 c d:ℝ)*0.00001
    let height := max (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)
    projectedBlockThreshold k e height+0.001 ≤ windowParentRowExponents row η j ⟨k,by omega⟩ := by
  intro j height
  let v := gridLayerIndex M X (4*0.15605) 0.00001 c d
  have both := lowMiddleWindowRowRange row window
  have layer := (gridLayerIndex_spec M x1 (by norm_num : 0 ≤ (4*0.15605:ℝ))
    (by norm_num : 0 < (0.00001:ℝ)) c d).1
  have vh : (v:ℝ) ≤ ((4*0.15605/5:ℝ)/0.00001) :=
    (Nat.cast_le.mpr layer).trans (Nat.floor_le (by norm_num))
  have j0 : 0 ≤ j := by change 0 ≤ (v:ℝ)*0.00001; positivity
  have jmax : j ≤ 4*0.15605/5 := by
    change (v:ℝ)*0.00001 ≤ _
    exact (le_div_iff₀ (by norm_num)).mp vh
  have hmax : height ≤ 0.60001 := by
    obtain ⟨lo,hi⟩ := both
    dsimp only [height,leftWindowGridWeight]
    exact max_le (by linarith) (by linarith)
  have er : (256:ℝ) ≤ (e:ℝ) := by exact_mod_cast large
  have ep : 0 < (e:ℝ) := by linarith
  rcases show k=1 ∨ k=2 by omega with rfl | rfl
  · have lim : projectedBlockThreshold 1 e height ≤ 0.06 := by
      norm_num [projectedBlockThreshold,Real.rpow_one]
      exact (div_le_iff₀ ep).mpr (by linarith)
    have floor : (0.0652:ℝ) ≤ windowParentRowExponents row η j 1 := by
      cases row with
      | low =>
        have t := le_max_right (η-1.16) (0:ℝ)
        change _ ≤ 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0+j
        linarith
      | middle i =>
        change _ ≤ middleSurfaceExponent (middleWindowRows i).tSurface η+j
        have t : (0.0837:ℝ) ≤ middleSurfaceExponent (middleWindowRows i).tSurface η :=
          (le_max_left ..).trans (le_max_left ..)
        linarith
    change projectedBlockThreshold 1 e height+0.001 ≤ windowParentRowExponents row η j 1
    linarith only [lim,floor]
  · have sqrt : (16:ℝ) ≤ (e:ℝ)^(1/(2:ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by norm_num; exact large)
    have lim : projectedBlockThreshold 2 e height ≤ 0.06 := by
      change (1+1/(2:ℝ))*height/(e:ℝ)^(1/(2:ℝ)) ≤ _
      exact (div_le_iff₀ (Real.rpow_pos_of_pos ep _)).mpr (by linarith)
    have floor : (0.0652:ℝ) ≤ windowParentRowExponents row η j 2 := by
      have t := windowParentThreefoldLowerBound row η j
      cases row with
      | low => exact (by norm_num : (0.0652:ℝ) ≤ 0.06825).trans t
      | middle i =>
        exact (show (0.0652:ℝ) ≤ if (middleWindowRows i).upper then 0.0652 else 0.06725 by
          split_ifs <;> norm_num).trans t
    change projectedBlockThreshold 2 e height+0.001 ≤ windowParentRowExponents row η j 2
    linarith only [lim,floor]

/-- The short height of the selected block suffices for its
original integral minors. The degree and starting scale precede
all grid layers and all parents of bounded projected degree. -/
theorem gridProjectedBalancedSideShortCutAtWidth {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (H J R γ : ℝ) (hH : 0 < H) (hγ : 0 < γ) (E : ℕ) (ω : ℝ) (hω : 0 ≤ ω) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {θ : 𝓞 K} {μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        0 < M → 0 < balance →
        ∀ (side : Bool), gridChartProjectionDropsOne G s.1.1 side →
          ∀ Q : GridProjectedPiece, (if side then s.2.2 else s.2.1) = some Q →
          ∀ v : ℤ, gridChartProjectedGoodAway G L u (some s.1,V) v →
          let I := chartProjectionIdeal s.1.1 (gridChartProjection G side)
          let k := affineDimension I
          let j := (gridLayerIndex M X ω 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
          let h := if side then ((5-2*η)-ω)/5+j+0.00001 else (η-ω)/5+j+0.00001
          let primes := cumulativeBlockPrimes A i
          D ≤ G.degree i →
          (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
            ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
          0 < k → k ≤ 4 → k ≤ affineDimension Q.1 →
          ∀ (e : ℕ), 0 < e → e ≤ E → affineDegree I = (e:ℚ) →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → projectedBlockThreshold k e h+γ ≤ ρ →
            (∀ p ∈ primes, p.Prime) →
            X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ v), p) : ℝ) →
            gridProjectedStrictChild G L s u i V A := by
  obtain ⟨basis,C,hC,size⟩ := reducedIntegralPairedHeights T (max H J) (hH.trans_le (le_max_left ..))
  obtain ⟨D,cut⟩ := gridProjectedShortCut E C R γ hC hγ
  refine ⟨D,?_⟩
  filter_upwards [cut,eventually_gt_atTop (1:ℝ)] with
    X cut x1 ι d r G L s u label i V A state θ μ M η balance l b box mpos bp side drop Q selected v good
    I k j h primes room spanCols kp k4 full e ep eE degree ρ ρ0 ρR budget prime product
  let W := shortBasisMatrix (basis M (if side then box.cells.2 else box.cells.1))
  let content (z : ι) : ℤ := if hz : z ∈ G.box then
    if side then (box.content ⟨z,hz⟩).2 else (box.content ⟨z,hz⟩).1 else 1
  let block (z : ι) := if side then (G.dir z).2 else (G.dir z).1
  let α (z : G.box) := (box.sample z).2.1
  let β (z : G.box) := (box.sample z).2.2
  let sample (z : G.box) := if side then β z else α z
  have axes (z : G.box) : integralGridAxis T (α z) = l ∧ integralGridAxis T (β z) = b :=
    Prod.ext_iff.mp (congrArg Prod.fst (box.label z))
  have rep (z : G.box) : (fun k => content z*(block z).val k) = integralGridVector T (sample z) := by
    funext coord
    cases side
    · simpa [content,block,sample,α,z.property,integralGridVector,(axes z).1] using box.leftRep z coord
    · simpa [content,block,sample,β,z.property,integralGridVector,(axes z).2] using box.rightRep z coord
  have live (z : G.box) : sample z ≠ 0 := by
    have inc := gridChartBalancedIncidence box bp z
    cases side
    · exact inc.1
    · exact inc.2.1
  have nz (z : G.box) : content z ≠ 0 := by
    intro zero
    have a : integralGridVector T (sample z) 0 ≠ 0 := by
      simpa [integralGridVector] using integralGridAxisNeZero T (sample z) (live z)
    exact a (by rw [← congrFun (rep z) 0,zero,zero_mul])
  have height (z : G.box) (coord : Fin 5) :
      |(W.mulVec (fun o => content z*(block z).val o) coord:ℝ)| ≤ C*X^h := by
    obtain ⟨al,be,_⟩ := gridChartBalancedIncidence box bp z
    have bound := size M X ω 0.00001 η (5-2*η) (box.sample z).1 (α z) (β z)
      mpos x1 hω (by norm_num) al be
      (fun i => (box.height z i).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
      (fun i => (box.height z i).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    dsimp only [α,β] at bound
    rw [box.label z] at bound
    have heights := bound.2.2 coord
    rw [rep,shortBasisMatrixValue]
    cases side
    · exact heights.1
    · exact heights.2
  have unit : IsUnit W.det := by
    let _ : Invertible W := (basis M (if side then box.cells.2 else box.cells.1)).invertibleToMatrix (Pi.basisFun ℤ (Fin 5))
    exact Matrix.isUnit_det_of_invertible W
  exact cut h ρ ρ0 ρR G L s u label i V A state side drop Q selected v good W unit content
    (fun z hz => nz ⟨z,hz⟩) room spanCols kp k4 full e ep eE degree budget prime product
    (fun z hz => height ⟨z,hz⟩)

/-- The single-block short cut on the low and middle grids. -/
theorem gridProjectedBalancedSideShortCut {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (H J R γ : ℝ) (hH : 0 < H) (hγ : 0 < γ) (E : ℕ) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {θ : 𝓞 K} {μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        0 < M → 0 < balance →
        ∀ (side : Bool), gridChartProjectionDropsOne G s.1.1 side →
          ∀ Q : GridProjectedPiece, (if side then s.2.2 else s.2.1) = some Q →
          ∀ v : ℤ, gridChartProjectedGoodAway G L u (some s.1,V) v →
          let I := chartProjectionIdeal s.1.1 (gridChartProjection G side)
          let k := affineDimension I
          let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
          let h := if side then leftWindowGridWeight (5-2*η)+j else leftWindowGridWeight η+j
          let primes := cumulativeBlockPrimes A i
          D ≤ G.degree i →
          (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
            ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
          0 < k → k ≤ 4 → k ≤ affineDimension Q.1 →
          ∀ (e : ℕ), 0 < e → e ≤ E → affineDegree I = (e:ℚ) →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → projectedBlockThreshold k e h+γ ≤ ρ →
            (∀ p ∈ primes, p.Prime) →
            X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ v), p) : ℝ) →
            gridProjectedStrictChild G L s u i V A := by
  simpa only [leftWindowGridWeight,add_right_comm _ (0.00001:ℝ) _] using
    gridProjectedBalancedSideShortCutAtWidth T H J R γ hH hγ E (4*0.15605) (by norm_num)

/-- The comparison stated with the maximum of the two short heights. -/
theorem gridProjectedBalancedShortCut {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (H J R γ : ℝ) (hH : 0 < H) (_hJ : 0 < J) (hγ : 0 < γ) (E : ℕ) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {θ : 𝓞 K} {μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        0 < M → 0 < balance →
        ∀ (side : Bool), gridChartProjectionDropsOne G s.1.1 side →
          ∀ Q : GridProjectedPiece, (if side then s.2.2 else s.2.1) = some Q →
          ∀ v : ℤ, gridChartProjectedGoodAway G L u (some s.1,V) v →
          let I := chartProjectionIdeal s.1.1 (gridChartProjection G side)
          let k := affineDimension I
          let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
          let h := max (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)
          let primes := cumulativeBlockPrimes A i
          D ≤ G.degree i →
          (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
            ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
          0 < k → k ≤ 4 → k ≤ affineDimension Q.1 →
          ∀ (e : ℕ), 0 < e → e ≤ E → affineDegree I = (e:ℚ) →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → projectedBlockThreshold k e h+γ ≤ ρ →
            (∀ p ∈ primes, p.Prime) →
            X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ v), p) : ℝ) →
            gridProjectedStrictChild G L s u i V A := by
  obtain ⟨D,cut⟩ := gridProjectedBalancedSideShortCut T H J R γ hH hγ E
  refine ⟨D,cut.mono ?_⟩
  intro X cut ι d r G L s u label i V A state θ μ M η balance l b box mpos bp side drop Q selected v good
    I k j h primes room spanCols kp k4 full e ep eE degree ρ ρ0 ρR budget prime product
  refine cut G L s u label i V A state box mpos bp side drop Q selected v good
    room spanCols kp k4 full e ep eE degree ρ ρ0 ρR (le_trans ?_ budget) prime product
  have height : (if side then leftWindowGridWeight (5-2*η)+j else leftWindowGridWeight η+j) ≤ h := by
    cases side
    · exact le_max_left ..
    · exact le_max_right ..
  apply add_le_add_left
  unfold projectedBlockThreshold
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left height (by positivity)) (by positivity)

/-- The low-window curve-base rows (2U/3) and (U/2), and the
middle-window (U/2) row, with the actual grid layer included. -/
theorem gridProjectedDirectionCurveThreshold (row : LowMiddleWindowRow) {η j : ℝ}
    (window : windowParentRowContains row η) (hj : 0 ≤ j) (e : ℕ)
    (degree : 4 ≤ e ∨ row = .low ∧ 3 ≤ e) :
    projectedBlockThreshold 1 e (leftWindowGridWeight η+j)+0.000001 ≤
      windowParentRowExponents row η j 1 := by
  have uh : 0 ≤ leftWindowGridWeight η+j := by
    have lo := (lowMiddleWindowRowRange row window).1
    unfold leftWindowGridWeight
    linarith
  have compare (d : ℕ) (dp : 0 < d) (de : d ≤ e) :
      projectedBlockThreshold 1 e (leftWindowGridWeight η+j) ≤ 2*(leftWindowGridWeight η+j)/(d:ℝ) := by
    norm_num [projectedBlockThreshold, Real.rpow_one]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr dp) (Nat.cast_le.mpr de)
  cases row with
  | low =>
    have hi : η ≤ 1.2501 := window.2
    have e3 : 3 ≤ e := degree.elim (fun h => by omega) And.right
    have small := compare 3 (by decide) e3
    have ramp := le_max_left (η-1.16) (0:ℝ)
    change _ ≤ 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0+j
    simp only [leftWindowGridWeight] at small ⊢
    norm_num at small
    linarith
  | middle b =>
    have floor : leftWindowGridWeight η/2+0.000001 ≤ middleSurfaceExponent (middleWindowRows b).tSurface η :=
      (le_max_right ..).trans (le_max_left ..)
    have e4 : 4 ≤ e := degree.resolve_right (by rintro ⟨h,_⟩; cases h)
    have small := compare 4 (by decide) e4
    change _ ≤ middleSurfaceExponent (middleWindowRows b).tSurface η+j
    linarith

/-- In the direction-curve rows the actual refined class cuts at the
surface exponent. The lower projected strata cut by their own equations.
The full stratum uses the left short height and the same primes. -/
theorem gridProjectedDirectionCurveCut {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (H J R : ℝ) (hH : 0 < H) (E : ℕ) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {θ : 𝓞 K} {μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
        (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        0 < M → 0 < balance → ∀ row : LowMiddleWindowRow, windowParentRowContains row η →
        gridChartProjectionDropsOne G s.1.1 false →
        ∀ v : ℤ, gridChartProjectedGoodAway G L u (some s.1,V) v →
        let I := chartProjectionIdeal s.1.1 (gridChartProjection G false)
        let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
        let ρ := windowParentRowExponents row η j 1
        let primes := cumulativeBlockPrimes A i
        D ≤ G.degree i → patchDegreeBudget 4 0 4 (32*gridTreeDegree G i) ≤ G.degree i →
        (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
          ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
        affineDimension I = 1 → ∀ e : ℕ, (4 ≤ e ∨ row = .low ∧ 3 ≤ e) →
        e ≤ E → affineDegree I = (e:ℚ) → ρ ≤ R →
        (∀ p ∈ primes, p.Prime) →
        X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ v), p) : ℝ) →
        gridProjectedStrictChild G L s u i V A := by
  obtain ⟨D,cut⟩ := gridProjectedBalancedSideShortCut T H J R 0.000001 hH (by norm_num) E
  refine ⟨D,cut.mono ?_⟩
  intro X cut ι d r G L s u label i V A state θ μ M η balance l b box mpos bp row window drop v good
    I j ρ primes room strata spanCols dim e de eE degree ρR prime product
  have valid := good
  obtain ⟨C,eq,tests⟩ := valid
  have same : C = s.1 := (Option.some.inj eq).symm
  subst C
  obtain ⟨Q,found,_⟩ := tests false drop
  have selected := (gridProjectedSelectedLabel G L s u label false drop).symm.trans found
  by_cases lower : affineDimension Q.1 < affineDimension I
  · exact gridProjectedLowerStratumDrop G L s u label i V A state false drop Q selected lower strata spanCols
  have j0 : 0 ≤ j := by dsimp [j]; positivity
  have ep : 0 < e := by rcases de with h | ⟨_,h⟩ <;> omega
  have budget := gridProjectedDirectionCurveThreshold row window j0 e de
  have h0 : 0 ≤ leftWindowGridWeight η+j := by
    have lo := (lowMiddleWindowRowRange row window).1
    unfold leftWindowGridWeight
    linarith
  have ρ0 : 0 ≤ ρ := (by unfold projectedBlockThreshold; positivity :
    0 ≤ projectedBlockThreshold 1 e (leftWindowGridWeight η+j)+0.000001).trans budget
  have kpos : 0 < affineDimension I := dim.symm ▸ Nat.one_pos
  have k4 : affineDimension I ≤ 4 := dim.symm ▸ (by decide : 1 ≤ 4)
  refine cut G L s u label i V A state box mpos bp false drop Q selected v good
    room spanCols kpos k4 (le_of_not_gt lower) e ep eE degree ρ ρ0 ρR ?_ prime product
  change projectedBlockThreshold (affineDimension I) e (leftWindowGridWeight η+j)+0.000001 ≤ ρ
  rwa [dim]

end
end SquareFreeQuintic
