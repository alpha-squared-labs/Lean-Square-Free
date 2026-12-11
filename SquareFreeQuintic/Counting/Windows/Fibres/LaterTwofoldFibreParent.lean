/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fibres.LaterTwofoldFibreBudget
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCurveParent

/-! The two curve projections cut the actual later twofold classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

abbrev laterCurveFibreRow (_row : LaterWindowRow) (right : Bool) (e : ℕ) (j : ℝ) : Prop :=
  0 ≤ j ∧ (right=false → e≤3)

/-- On the slope-one ray the same finite original-coordinate
determinant treats either base curve in the applicable degree range. -/
theorem laterFibreCurveSequenceEstimate {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (row : LaterWindowRow) (right : Bool) :
    FibreSequenceEstimate T θ (laterWindowGridWidth row) (fun η => η ∈ laterWindowInterval row)
      (fun η j => laterWindowExponents row η j 1) 1 right (laterCurveFibreRow row right) := by
  intro A₀ B₀ hA hB roots C₀ one K Kfield Kalg D e ep d vol dim mixed curve base M X η j large mesh window allowed
  have wp : 0 < laterWindowGridWidth row := by cases row <;> norm_num [laterWindowGridWidth]
  have strict := laterTwofoldCurveFibreThreshold (D 0) row right e ep d (dim 0) (mixed 0) (curve 0) (allowed 0).2
  apply fibreCurveSequenceBudgetOfRay T θ hA hB one right K D e d vol dim mixed curve base M X η j
    large _ wp mesh 1 1 (by decide) (by decide) 0.704 (laterTwofoldCutoff row)
  · simpa only [Nat.cast_one,div_one] using strict
  · intro n
    simpa only [Nat.cast_one,div_one,one_mul] using
      And.intro (laterCurveFibreHeight row (η n) (window n))
        (laterTwofoldCutoff_le row (η n) (j n) (allowed n).1)

/-- The slope-one rows and the short left block are applied to the
same refined class with the same selected projection stratum. -/
theorem gridProjectedLaterTwofoldFibreDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (L : GridChartProjectionCovers G)
        (s : GridProjectedNode) [s.1.1.IsPrime] (u : G.box) (_label : gridProjectedLabel G L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt G i u (some s.1,V))
        {M : ℕ} {η : ℝ} {l b : Fin 5} (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
        ∀ row : LaterWindowRow, η ∈ laterWindowInterval row → X^(laterWindowGridWidth row) ≤ (M:ℝ) →
        affineDimension s.1.1 = 2 → gridTreeDegree G i ≤ cap →
        degree ≤ G.degree i → patchDegreeBudget 4 0 4 (32*gridTreeDegree G i) ≤ G.degree i →
        (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
          ∃ c, Fintype.linearCombination ℂ (G.columns i s.1) c = P) →
        ∀ bad : ℤ, gridChartGoodAway G u (some s.1,V) bad →
        gridChartProjectedGoodAway G L u (some s.1,V) bad →
        let j := (gridLayerIndex M X (4*laterWindowGridWidth row) 0.00001 box.cells.1 box.cells.2 : ℝ)*0.00001
        let ρ := laterWindowExponents row η j 1
        let primes := cumulativeBlockPrimes A i
        (∀ p ∈ primes, p.Prime) →
        X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ bad), p) : ℝ) →
        ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ s.1.1))),
          (∀ k, D.θ k = T.σ k (θ:K)) → GridChartBranchCoordinates T G s.1 l b D →
          ∀ right : Bool, Algebra.trdeg ℂ (blockField (if right then D.b else D.a)) = 1 →
            gridProjectedStrictChild G L s u i V A := by
  classical
  have ω0 (row : LaterWindowRow) : 0 ≤ 4*laterWindowGridWidth row := by
    cases row <;> norm_num [laterWindowGridWidth]
  have ω1 (row : LaterWindowRow) : 4*laterWindowGridWidth row ≤ 1 := by
    cases row <;> norm_num [laterWindowGridWidth]
  choose shortDegree short using fun row : LaterWindowRow =>
    gridProjectedBalancedSideShortCutAtWidth T H J 1 0.000001 hH (by norm_num) (4*cap)
      (4*laterWindowGridWidth row) (ω0 row)
  let degree := (univ : Finset LaterWindowRow).sup shortDegree
  obtain ⟨analyticDegree,analytic⟩ := gridChartFibreDropForWindows T θ model μ cap H J balance hH hJ bp 1
    laterWindowGridWidth (fun row η => η ∈ laterWindowInterval row) (fun row η j => laterWindowExponents row η j 1)
    laterCurveFibreRow (laterFibreCurveSequenceEstimate T θ)
  refine ⟨max degree analyticDegree,?_⟩
  filter_upwards [eventually_all.mpr short,analytic,eventually_gt_atTop (1:ℝ)] with X short analytic big
  intro ι d r G L s prime u label i V A state M η l b box row window mesh dim stage room strata span
    bad good goodProjection j ρ primes primeMembers product D roots coords right projection
  have dim' : affineDimension s.1.1 = 1+1 := dim
  obtain ⟨baseDim,e,ep,_,baseDeg,degreeBound⟩ := gridChartProjectedDegrees T G s.1 l b D coords 1 dim' right projection
  have parentDeg : affineDegree s.1.1 ≤ cap := by
    obtain ⟨C,same,_,_,deg,_,_,_⟩ := state
    obtain rfl := Option.some.inj same
    exact deg.trans (by exact_mod_cast stage)
  have drop : gridChartProjectionDropsOne G s.1.1 right := by
    unfold gridChartProjectionDropsOne
    exact (congrArg (·+1) baseDim).trans dim'.symm
  have j0 : 0 ≤ j := by dsimp [j]; positivity
  by_cases isShort : right=false ∧ 4 ≤ e
  · obtain ⟨rfl,de⟩ := isShort
    have ecap : e ≤ 4*cap := by
      apply (Nat.cast_le (α := ℚ)).mp
      push_cast
      have h : (2:ℚ)*e ≤ 4*affineDegree s.1.1 := by norm_num at degreeBound ⊢; exact degreeBound
      linarith [mul_le_mul_of_nonneg_left parentDeg (by norm_num : (0:ℚ) ≤ 4), Nat.cast_nonneg (α := ℚ) e]
    have mpos : 0 < M := by
      exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans big) (laterWindowGridWidth row)).trans_le mesh
    let I := chartProjectionIdeal s.1.1 (gridChartProjection G false)
    change affineDimension I=1 at baseDim
    change affineDegree I=(e:ℚ) at baseDeg
    obtain ⟨C,same,tests⟩ := goodProjection
    have eq : C=s.1 := (Option.some.inj same).symm
    subst C
    obtain ⟨Q,found,_⟩ := tests false drop
    have selected := (gridProjectedSelectedLabel G L s u label false drop).symm.trans found
    by_cases lower : affineDimension Q.1 < affineDimension I
    · exact gridProjectedLowerStratumDrop G L s u label i V A state false drop Q selected lower strata span
    have index := (gridLayerIndex_spec M big (ω0 row) (by norm_num : 0 < (0.00001:ℝ)) box.cells.1 box.cells.2).1
    have upper := ((Nat.cast_le (α := ℝ)).mpr index).trans
      (Nat.floor_le (div_nonneg (div_nonneg (ω0 row) (by norm_num)) (by norm_num : 0 ≤ (0.00001:ℝ))))
    have layer : j ≤ 4*laterWindowGridWidth row/5 := (le_div_iff₀ (by norm_num : 0 < (0.00001:ℝ))).mp upper
    have bounded : j ≤ 1 := by linarith only [layer,ω1 row]
    have ρ0 : 0 ≤ ρ := (show 0 ≤ laterTwofoldCutoff row by cases row <;> norm_num [laterTwofoldCutoff]).trans
      (laterTwofoldCutoff_le row η j j0)
    have roomShort : shortDegree row ≤ G.degree i :=
      (Finset.le_sup (f := shortDegree) (mem_univ row)).trans ((le_max_left ..).trans room)
    refine short row G L s u label i V A state box mpos bp false drop Q selected bad
      ⟨s.1,rfl,tests⟩ roomShort span (by change 0 < affineDimension I; rw [baseDim]; decide)
      (by change affineDimension I ≤ 4; rw [baseDim]; decide) (le_of_not_gt lower)
      e ep ecap baseDeg ρ ρ0 (laterTwofoldExponents_le_one row η j window bounded) ?_ primeMembers product
    change projectedBlockThreshold (affineDimension I) e ((η-4*laterWindowGridWidth row)/5+j+0.00001)+0.000001 ≤ ρ
    rw [baseDim]
    exact laterTwofoldLeftBlockThreshold row η j window j0 e de
  · apply gridProjectedStrictChildOfNodeBox G L s u label i V A state
    let G' := gridProjectedNodeBox G L s
    let z : G'.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    let S := primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ bad)
    let q : GridChartFibreCaseAt T θ μ cap H J balance (laterWindowGridWidth row)
        (fun η => η ∈ laterWindowInterval row) (fun η j => laterWindowExponents row η j 1) 1 right l b X :=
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
    have same : v=e := Nat.cast_injective (R := ℚ) (hv.symm.trans baseDeg)
    subst v
    exact ⟨j0,fun hr => Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (fun he => isShort ⟨hr,he⟩))⟩

end
end SquareFreeQuintic
