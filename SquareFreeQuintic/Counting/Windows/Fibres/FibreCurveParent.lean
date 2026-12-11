/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.FibreSurfaceParent
public import SquareFreeQuintic.Determinant.Fibres.Curves.FibreCurveSequence
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedBalancedCut

/-! The curve-base rows on actual cumulative classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The analytic curve-base rows use both height scales and a nonnegative
layer. The remaining left rows admit the single-block short cut. -/
abbrev fibreCurveWindowRow (row : LowMiddleWindowRow) (right : Bool) (e : ℕ) (j : ℝ) : Prop :=
  0 ≤ j ∧ (right = false → e ≤ 2 ∨ e = 3 ∧ row ≠ .low)

private theorem fibreCurveWindowSequenceEstimate {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (row : LowMiddleWindowRow) (right : Bool) :
    FibreWindowSequenceEstimate T θ row 1 right (fibreCurveWindowRow row right) := by
  intro A₀ B₀ hA hB roots C₀ one F field algebra D e ep d vol dim mixed projected base M X η j large mesh window allowed
  exact fibreCurveSequenceBudget T θ hA hB one row right F D e ep d vol dim mixed projected
    (allowed 0).2 base M X η j large mesh window (fun n => (allowed n).1)

/-- A common degree and initial scale give a strict child in each of the
analytic curve-base rows, using the actual original integral minors. -/
theorem gridChartFibreCurveDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5)
        (p : GridChartFibreCase T θ μ cap H J balance row 1 right l b X),
        gridChartFibreCaseAllows p (fibreCurveWindowRow row right) → degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks :=
  gridChartFibreDrop T θ model μ cap H J balance hH hJ bp 1 fibreCurveWindowRow
    (fibreCurveWindowSequenceEstimate T θ)


private theorem fibreCurveThresholdCap :
    ∃ R : ℝ, ∀ (row : LowMiddleWindowRow) (η j : ℝ),
      windowParentRowContains row η → j ≤ 1 → windowParentRowExponents row η j 1 ≤ R := by
  have compactBound (i : Fin 9) :
      BddAbove ((fun η => middleSurfaceExponent (middleWindowRows i).tSurface η) '' Set.Icc (1:ℝ) 1.485) := by
    apply (isCompact_Icc.image ?_).bddAbove
    unfold middleSurfaceExponent middleTiltedCost shortLatticeThreshold leftWindowGridWeight
    fun_prop
  choose bound hb using compactBound
  let S := ∑ i, max 0 (bound i)
  refine ⟨2+S,fun row η j window hj => ?_⟩
  have nonneg : 0 ≤ S := sum_nonneg (fun i _ => le_max_left ..)
  cases row with
  | low =>
    change 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (η-1.16) 0+j ≤ 2+S
    have ramp : max (η-1.16) 0 ≤ 1.2501-1.16 :=
      max_le (sub_le_sub_right window.2 _) (by norm_num)
    have compare := mul_le_mul_of_nonneg_left ramp
      (by norm_num : (0:ℝ) ≤ (0.0854-0.08385)/(1.2501-1.16))
    linarith
  | middle i =>
    change middleSurfaceExponent (middleWindowRows i).tSurface η+j ≤ 2+S
    have step := hb i (Set.mem_image_of_mem _ (lowMiddleWindowRowRange (.middle i) window))
    have sumBound := (le_max_right 0 (bound i)).trans
      (single_le_sum (f := fun i => max 0 (bound i)) (fun b _ => le_max_left ..) (mem_univ i))
    linarith

/-- The short left-block rows and the analytic rows exhaust the
two-dimensional parents with a curve projection in the low and middle
windows. The cut is made on the actual refined class. -/
theorem gridProjectedTwofoldFibreDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {M : ℕ} {η : ℝ} {l b : Fin 5} (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ row : LowMiddleWindowRow, windowParentRowContains row η →
        affineDimension s.1.1 = 2 → gridTreeDegree G i ≤ cap →
        degree ≤ G.degree i → patchDegreeBudget 4 0 4 (32*gridTreeDegree G i) ≤ G.degree i →
        (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
          ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
        ∀ bad : ℤ, gridChartGoodAway G u (some s.1,V) bad →
        gridChartProjectedGoodAway G L u (some s.1,V) bad →
        let j := (gridLayerIndex M X (4*0.15605) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
        let ρ := windowParentRowExponents row η j 1
        let primes := cumulativeBlockPrimes A i
        (∀ p ∈ primes, p.Prime) →
        X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ bad), p) : ℝ) →
        ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ s.1.1))),
          (∀ k, D.θ k = T.σ k (θ:K)) → GridChartBranchCoordinates T G s.1 l b D →
          ∀ right : Bool, Algebra.trdeg ℂ (blockField (if right then D.b else D.a)) = 1 →
            gridProjectedStrictChild G L s u i V A := by
  classical
  obtain ⟨R,above⟩ := fibreCurveThresholdCap
  obtain ⟨shortDegree,short⟩ := gridProjectedDirectionCurveCut T H J R hH (4*cap)
  obtain ⟨analyticDegree,analytic⟩ := gridChartFibreCurveDrop T θ model μ cap H J balance hH hJ bp
  refine ⟨max shortDegree analyticDegree,?_⟩
  filter_upwards [short,analytic,eventually_gt_atTop (1:ℝ)] with X short analytic big
  intro ι d r G L s prime u label i V A state M η l b box mesh row window dim stage room strata span
    bad good goodProjection j ρ primes primeMembers product D roots coords right projection
  have dim' : affineDimension s.1.1 = 1+1 := dim
  obtain ⟨baseDim,e,_,_,baseDeg,degreeBound⟩ := gridChartProjectedDegrees T G s.1 l b D coords 1 dim' right projection
  have parentDeg : affineDegree s.1.1 ≤ cap := by
    obtain ⟨C,same,_,_,deg,_,_,_⟩ := state
    obtain rfl := Option.some.inj same
    exact deg.trans (by exact_mod_cast stage)
  have drop : gridChartProjectionDropsOne G s.1.1 right := by
    unfold gridChartProjectionDropsOne
    exact (congrArg (·+1) baseDim).trans dim'.symm
  by_cases isShort : right = false ∧ (4 ≤ e ∨ row = .low ∧ 3 ≤ e)
  · obtain ⟨rfl,de⟩ := isShort
    have ecap : e ≤ 4*cap := by
      apply (Nat.cast_le (α := ℚ)).mp
      push_cast
      have h : (2:ℚ)*e ≤ 4*affineDegree s.1.1 := by norm_num at degreeBound ⊢; exact degreeBound
      linarith [mul_le_mul_of_nonneg_left parentDeg (by norm_num : (0:ℚ) ≤ 4), Nat.cast_nonneg (α := ℚ) e]
    have mpos : 0 < M := by
      exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans big) (0.15605:ℝ)).trans_le mesh
    have layer := (gridLayerIndex_spec M big (by norm_num : (0:ℝ) ≤ 4*0.15605)
      (by norm_num : 0 < (0.00001:ℝ)) box.cells.1 box.cells.2).1
    have bounded : j ≤ 1 := by
      have upper := (Nat.cast_le.mpr layer).trans (Nat.floor_le (by norm_num :
        (0:ℝ) ≤ ((4*0.15605)/5)/0.00001))
      dsimp only [j]
      linarith
    exact short G L s u label i V A state box mpos bp row window drop bad goodProjection
      ((le_max_left ..).trans room) strata span baseDim e de ecap baseDeg (above row η j window bounded) primeMembers product
  · apply gridProjectedStrictChildOfNodeBox G L s u label i V A state
    let G' := gridProjectedNodeBox G L s
    let z : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    let S := primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ bad)
    let q : GridChartFibreCase T θ μ cap H J balance row 1 right l b X :=
      { ι := ι, d := d, r := r, M := M, η := η, j := j, window := window, mesh := mesh
        tree := G', box := gridProjectedBalancedBox T G L s box, stage := i, centre := z, parent := s.1
        prime := prime, V := V, blocks := A, state := state, dimension := dim, degreeBound := parentDeg
        spanColumns := span, bad := bad, good := good, primes := S, subset := filter_subset _ _
        primeMembers := fun p hp => primeMembers p (mem_filter.mp hp).1
        avoids := fun p hp => (mem_filter.mp hp).2, product := product
        branch := D, roots := roots
        coordinates := ⟨coords.leftScale,coords.rightScale,coords.leftNonzero,coords.rightNonzero,coords.left,coords.right⟩
        projection := projection }
    apply analytic row right l b q _ ((le_max_right ..).trans room)
    intro v hv
    have same : v = e := Nat.cast_injective (R := ℚ) (hv.symm.trans baseDeg)
    subst v
    refine ⟨by dsimp [q,j]; positivity,fun hright => ?_⟩
    have small : ¬ (4 ≤ e ∨ row = .low ∧ 3 ≤ e) := fun h => isShort ⟨hright,h⟩
    by_cases lowDegree : e ≤ 2
    · exact Or.inl lowDegree
    · refine Or.inr ⟨by omega,fun h => ?_⟩
      exact small (Or.inr ⟨h,by omega⟩)

end
end SquareFreeQuintic
