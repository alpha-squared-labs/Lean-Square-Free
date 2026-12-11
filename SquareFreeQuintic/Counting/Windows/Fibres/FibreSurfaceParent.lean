/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceMinor
public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceSequence
public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceSample
public import SquareFreeQuintic.Geometry.Charts.ChartProjectedBranch
public import SquareFreeQuintic.Determinant.Grid.ConjugateGridSample
public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedCover

/-! The uniform bounded-degree cut above a projected base on the actual cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

/-- One cumulative class over a base of codimension one in the parent.
The scale, mesh and prime product refer to the same original paired grid box. -/
structure GridChartFibreCaseAt {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H J balance : ℝ)
    (w : ℝ) (heightRange : ℝ → Prop) (cutoff : ℝ → ℝ → ℝ) (slot : Fin 5) (right : Bool) (l b : Fin 5) (X : ℝ) where
  ι : Type
  d : ℕ
  r : ℕ
  M : ℕ
  η : ℝ
  j : ℝ
  window : heightRange η
  mesh : X^w ≤ (M:ℝ)
  tree : GridChartTree ι d
  box : GridChartBalancedBox T tree θ μ M X η H J balance l b
  stage : ℕ
  centre : tree.box
  parent : GridChartPiece
  [prime : parent.1.IsPrime]
  V : Submodule ℂ (Fin d → ℂ)
  blocks : Fin r → Finset ℕ
  state : gridChartStateAt tree stage centre (some parent,V)
  dimension : affineDimension parent.1 = slot.val+1
  degreeBound : affineDegree parent.1 ≤ cap
  spanColumns : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ tree.degree stage →
    ∃ v, Fintype.linearCombination ℂ (tree.columns stage parent) v = P
  bad : ℤ
  good : gridChartGoodAway tree centre (some parent,V) bad
  primes : Finset ℕ
  subset : primes ⊆ cumulativeBlockPrimes blocks stage
  primeMembers : ∀ p ∈ primes, p.Prime
  avoids : ∀ p ∈ primes, ¬(p:ℤ) ∣ bad
  product : X^(cutoff η j) ≤ ((∏ p ∈ primes,p:ℕ):ℝ)
  branch : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ parent.1))
  roots : ∀ i, branch.θ i = T.σ i (θ:K)
  coordinates : GridChartBranchCoordinates T tree parent l b branch
  projection : Algebra.trdeg ℂ (blockField (if right then branch.b else branch.a)) = slot.val

abbrev GridChartFibreCase {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H J balance : ℝ)
    (row : LowMiddleWindowRow) (slot : Fin 5) (right : Bool) (l b : Fin 5) (X : ℝ) :=
  GridChartFibreCaseAt T θ μ cap H J balance 0.15605 (windowParentRowContains row)
    (fun η j => windowParentRowExponents row η j slot) slot right l b X

/-- The dimension-three parent with a surface base. -/
abbrev GridChartFibreSurfaceCase {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (μ cap : ℕ) (H J balance : ℝ)
    (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5) (X : ℝ) :=
  GridChartFibreCase T θ μ cap H J balance row 2 right l b X

/-- The condition on the base degree and grid layer for a window row. -/
abbrev gridChartFibreCaseAllows {K : Type} [Field K] [NumberField K]
    {T : IntegralEmbeddingChart K 5} {θ : 𝓞 K} {μ cap : ℕ} {H J balance : ℝ}
    {w : ℝ} {heightRange : ℝ → Prop} {cutoff : ℝ → ℝ → ℝ} {slot : Fin 5} {right : Bool} {l b : Fin 5} {X : ℝ}
    (p : GridChartFibreCaseAt T θ μ cap H J balance w heightRange cutoff slot right l b X) (allowed : ℕ → ℝ → Prop) : Prop :=
  ∀ e : ℕ, affineDegree (chartProjectionIdeal p.parent.1 (gridChartProjection p.tree right)) = (e:ℚ) →
    allowed e p.j

/-- The analytic input for the bounded-degree argument, stated for moving
families with one fixed projected degree and mixed degree profile. -/
abbrev FibreSequenceEstimate {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (w : ℝ) (heightRange : ℝ → Prop) (cutoff : ℝ → ℝ → ℝ)
    (slot : Fin 5) (right : Bool) (allowed : ℕ → ℝ → Prop) : Prop :=
  ∀ {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}, IsUnit A₀.det → IsUnit B₀.det →
    ∀ {roots : Fin 5 → ℂ} {C₀ : ℝ}, 1 ≤ C₀ →
    ∀ (K : ℕ → Type) [_Kfield : ∀ n, Field (K n)] [_Kalg : ∀ n, Algebra ℂ (K n)]
      (D : ∀ n, Branch (K n)) (e : ℕ), 0 < e → ∀ (d : ℕ → ℕ), 0 < mixedVolume (slot.val+1) d 1 1 →
    (∀ n, Algebra.trdeg ℂ (K n) = ((slot.val+1:ℕ):Cardinal)) →
    (∀ n, MixedDegrees (D n) (slot.val+1) d) →
    (∀ n, projectedDegree (if right then (D n).b else (D n).a) slot.val e) →
    ∀ (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ),
    Tendsto X atTop atTop → (∀ n, (X n)^w ≤ (M n:ℝ)) →
    (∀ n, heightRange (η n)) → (∀ n, allowed e (j n)) →
    FibreSequenceBudget T θ cutoff slot right D base M X η j

abbrev FibreWindowSequenceEstimate {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (row : LowMiddleWindowRow)
    (slot : Fin 5) (right : Bool) (allowed : ℕ → ℝ → Prop) : Prop :=
  FibreSequenceEstimate T θ 0.15605 (windowParentRowContains row) (fun η j => windowParentRowExponents row η j slot)
    slot right allowed

private def fibreMixedProfile (r cap : ℕ) (p : Fin (r+1) → Fin (cap+1)) (i : ℕ) : ℕ :=
  if h : i < r+1 then (p ⟨i,h⟩).val else 0

/-- The finite-degree cutoff and initial scale precede the choice of the
parent, its analytic centre and all primes. The first selected child of
the actual cumulative kernel is strictly smaller. -/
theorem gridChartFibreDropOfEstimate {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance)
    (w : ℝ) (heightRange : ℝ → Prop) (cutoff : ℝ → ℝ → ℝ)
    (slot : Fin 5) (right : Bool) (l b : Fin 5)
    (allowed : ℕ → ℝ → Prop) (sequence : FibreSequenceEstimate T θ w heightRange cutoff slot right allowed) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ p : GridChartFibreCaseAt T θ μ cap H J balance w heightRange cutoff slot right l b X,
        gridChartFibreCaseAllows p allowed → degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  classical
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  let chart := conjugateIntegralChart T ref
  let A₀ := integralGridMatrix chart l
  let B₀ := integralGridMatrix chart b
  let θ₀ i := ref (gridFieldEmbeddings T i (θ:K))
  let Case (X : ℝ) := GridChartFibreCaseAt T θ μ cap H J balance w heightRange cutoff slot right l b X
  by_contra no
  have counterexample (n : ℕ) : ∃ (X : ℝ), max ((n:ℝ)+1) (2*‖θ₀ 0‖+1) ≤ X ∧
      ∃ p : Case X, gridChartFibreCaseAllows p allowed ∧ n ≤ p.tree.degree p.stage ∧
        ¬gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
    have bad : ∃ᶠ X : ℝ in atTop, ∃ p : Case X, gridChartFibreCaseAllows p allowed ∧ n ≤ p.tree.degree p.stage ∧
        ¬gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks :=
      (not_eventually.mp (fun h => no ⟨n,h⟩)).mono (fun X failure => by
        push Not at failure
        exact failure)
    exact frequently_atTop.mp bad _
  choose X large p accepts room stuck using counterexample
  have scale : Tendsto X atTop atTop := tendsto_atTop_mono (fun n =>
    (le_add_of_nonneg_right zero_le_one).trans ((le_max_left ..).trans (large n))) tendsto_natCast_atTop_atTop
  let _ : ∀ n, (p n).parent.1.IsPrime := fun n => (p n).prime
  let F n := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ (p n).parent.1)
  let D (n : ℕ) : Branch (F n) := (p n).branch
  let r := slot.val+1
  let degreeCap := 2^r*cap
  have rp : 0 < r := Nat.succ_pos _
  have dim (n : ℕ) : Algebra.trdeg ℂ (F n) = r := by
    exact (gridParentDimension (p n).parent.1).trans (congrArg Nat.cast (p n).dimension)
  let State := Fin (degreeCap+1) × (Fin (r+1) → Fin (degreeCap+1))
  have profiles (n : ℕ) : ∃ t : State, 0 < t.1.val ∧
      projectedDegree (if right then (D n).b else (D n).a) slot.val t.1.val ∧
      allowed t.1.val (p n).j ∧
      MixedDegrees (D n) r (fibreMixedProfile r degreeCap t.2) ∧
      0 < mixedVolume r (fibreMixedProfile r degreeCap t.2) 1 1 := by
    let q := p n
    obtain ⟨_,e,ep,esurf,deg,edeg⟩ := gridChartProjectedDegrees T q.tree q.parent l b
      (D n) q.coordinates slot.val q.dimension right q.projection
    have ecap : e ≤ degreeCap := by
      have oneR : (1:ℚ) ≤ (r:ℚ) := by exact_mod_cast rp
      apply (Nat.cast_le (α := ℚ)).mp
      calc
        (e:ℚ) ≤ (r:ℚ)*(e:ℚ) := le_mul_of_one_le_left (Nat.cast_nonneg _) oneR
        _ ≤ (2:ℚ)^r*affineDegree q.parent.1 := edeg
        _ ≤ (degreeCap:ℚ) := by
          simpa only [degreeCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
            mul_le_mul_of_nonneg_left q.degreeBound (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) r)
    obtain ⟨d,md,pos⟩ := existsMixedDegrees (D n) (dim n)
    have dcap := gridChartBranchVolumeBound q.parent (D n) q.coordinates q.dimension q.degreeBound md
    let v (i : Fin (r+1)) : Fin (degreeCap+1) :=
      ⟨d i,Nat.lt_succ_of_le (mixedDegreeCoefficientBound dcap i)⟩
    have same (a b : ℝ) : mixedVolume r (fibreMixedProfile r degreeCap v) a b = mixedVolume r d a b := by
      unfold mixedVolume
      refine sum_congr rfl (fun i hi => ?_)
      simp only [fibreMixedProfile,dite_eq_left (mem_range.mp hi),v]
    refine ⟨(⟨e,Nat.lt_succ_of_le ecap⟩,v),ep,esurf,accepts n e deg,?_,by rwa [same]⟩
    intro a b ha hb
    rw [same]
    exact md a b ha hb
  choose t data using profiles
  obtain ⟨s,frequency⟩ := frequently_exists.mp (Frequently.of_forall (fun n => ⟨t n,rfl⟩) :
    ∃ᶠ n in atTop, ∃ s : State, t n = s)
  obtain ⟨a,incr,fixed⟩ := extraction_of_frequently_atTop frequency
  have facts (n : ℕ) := fixed n ▸ data (a n)
  let d := fibreMixedProfile r degreeCap s.2
  have pos : 0 < mixedVolume r d 1 1 := (facts 0).2.2.2.2
  obtain ⟨C₀,one,samples⟩ := conjugateGridSample T ref balance bp
  have axes (n : ℕ) (z : (p n).tree.box) :
      integralGridAxis T ((p n).box.sample z).2.1 = l ∧ integralGridAxis T ((p n).box.sample z).2.2 = b :=
    Prod.ext_iff.mp (congrArg Prod.fst ((p n).box.label z))
  have paired (n : ℕ) (z : (p n).tree.box) :
      ∃ q : PairedDirectionPoint A₀ B₀ θ₀ C₀,
        q.z = 1/(((p n).box.sample z).1:ℝ) ∧
        q.left = integralGridDirection T ((p n).box.sample z).2.1 l ∧
        q.right = integralGridDirection T ((p n).box.sample z).2.2 b ∧
        directionRatios A₀ (integralDirection q.left) = gridConjugateRatio T ref ((p n).box.sample z).2.1 ∧
        directionRatios B₀ (integralDirection q.right) = gridConjugateRatio T ref ((p n).box.sample z).2.2 := by
    have atX := (le_max_right ((n:ℝ)+1) (2*‖θ₀ 0‖+1)).trans (large n)
    have big : 2*‖θ₀ 0‖ < ((p n).box.sample z).1 := by linarith [(p n).box.balanced z |>.1]
    exact samples θ μ _ _ _ l b (axes n z).1 (axes n z).2 big ((p n).box.balanced z).2
  choose pt time leftCell rightCell leftValue rightValue using paired
  obtain ⟨k,A,B,ℓ,ρ,saving,δ,C,hk,lp,dp,cp,selected⟩ := sequence
    (integralGridMatrixUnit chart l) (integralGridMatrixUnit chart b) one
    (fun n => F (a n)) (_Kfield := fun n => inferInstance) (_Kalg := fun n => inferInstance)
    (fun n => D (a n)) s.1.val (facts 0).1 d pos
    (fun n => dim (a n)) (fun n => (facts n).2.2.2.1) (fun n => (facts n).2.1)
    (fun n => pt (a n) (p (a n)).centre) (fun n => (p (a n)).M)
    (X ∘ a) (fun n => (p (a n)).η) (fun n => (p (a n)).j) (scale.comp incr.tendsto_atTop)
    (fun n => (p (a n)).mesh) (fun n => (p (a n)).window) (fun n => (facts n).2.2.1)
  have index : Tendsto (a ∘ k) atTop atTop := (incr.comp hk).tendsto_atTop
  have big := (scale.comp index).eventually (gridChartFibreDropOfMinorBounds T θ model rp lp
    H J C δ hH hJ cp dp (A := A) (B := B))
  obtain ⟨n,cut,roomIndex,oneX,atPrimes,margin,rows,menu,ind,estimate⟩ :=
    (big.and ((index.eventually (eventually_ge_atTop (A+B))).and selected)).exists
  let m := a (k n)
  let q := p m
  have product : (X m)^ρ ≤ ((∏ p ∈ q.primes,p:ℕ):ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le oneX atPrimes).trans q.product
  apply stuck m
  apply cut q.box bp q.centre q.stage q.parent q.V q.blocks q.state q.dimension q.spanColumns
    (roomIndex.trans (room m)) q.bad q.good q.primes q.subset q.primeMembers q.avoids ρ saving
    product margin q.branch q.roots q.coordinates rows menu ind
  intro pick
  apply estimate (fun i => pt m (pick i).val) _ _ ?_
    (fun i => leftValue m (pick i).val) (fun i => rightValue m (pick i).val)
  intro i
  let z := (pick i).val
  have ca (v : q.tree.box) : directionGridCell q.M (pt m v).left = q.box.cells.1 := by
    rw [leftCell m v]
    have h := congrArg (fun k => k.2.1) (q.box.label v)
    change directionGridCell q.M (integralGridDirection T (q.box.sample v).2.1
      (integralGridAxis T (q.box.sample v).2.1)) = q.box.cells.1 at h
    rwa [(axes m v).1] at h
  have cb (v : q.tree.box) : directionGridCell q.M (pt m v).right = q.box.cells.2 := by
    rw [rightCell m v]
    have h := congrArg (fun k => k.2.2) (q.box.label v)
    change directionGridCell q.M (integralGridDirection T (q.box.sample v).2.2
      (integralGridAxis T (q.box.sample v).2.2)) = q.box.cells.2 at h
    rwa [(axes m v).2] at h
  refine ⟨(ca z).trans (ca q.centre).symm,(cb z).trans (cb q.centre).symm,?_,?_⟩
  · rw [time m z]
    exact ⟨by positivity,one_div_le_one_div_of_le (zero_lt_one.trans_le oneX) (q.box.balanced z).1⟩
  · have ax := q.tree.axes z z.property
    have live := gridChartBalancedIncidence q.box bp z
    have lies := integralGridBranchImagePoint T q.parent.1 q.branch q.tree.vars q.tree.a q.tree.b l b
      (q.tree.dir z) ax.1 ax.2 _ _ q.coordinates.left q.coordinates.right (pick i).property.1.1
      _ _ _ _ live.1 live.2.1 (q.box.leftRep z) (q.box.rightRep z)
    intro P hP
    change eval (fibreSurfaceGridRatios right (pt m z)) P = 0
    unfold fibreSurfaceGridRatios
    rw [leftValue m z,rightValue m z]
    exact fibreSurfaceIdealAtPoint q.branch right _ _ lies P hP

theorem gridChartFibreDropAt {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance)
    (slot : Fin 5) (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5)
    (allowed : ℕ → ℝ → Prop) (sequence : FibreWindowSequenceEstimate T θ row slot right allowed) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ p : GridChartFibreCase T θ μ cap H J balance row slot right l b X,
        gridChartFibreCaseAllows p allowed → degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks :=
  gridChartFibreDropOfEstimate T θ model μ cap H J balance hH hJ bp 0.15605 (windowParentRowContains row)
    (fun η j => windowParentRowExponents row η j slot) slot right l b allowed sequence

/-- A degree and a starting scale common to both projected sides, all
window rows and all integral axes. This degree may be put into the
counting tree before choosing its root box or any child. -/
theorem gridChartFibreDropForWindows {K Row : Type} [Field K] [NumberField K] [Fintype Row]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) (slot : Fin 5)
    (w : Row → ℝ) (heightRange : Row → ℝ → Prop) (cutoff : Row → ℝ → ℝ → ℝ)
    (allowed : Row → Bool → ℕ → ℝ → Prop)
    (sequence : ∀ row right, FibreSequenceEstimate T θ (w row) (heightRange row) (cutoff row) slot right (allowed row right)) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ (row : Row) (right : Bool) (l b : Fin 5)
        (p : GridChartFibreCaseAt T θ μ cap H J balance (w row) (heightRange row) (cutoff row) slot right l b X),
        gridChartFibreCaseAllows p (allowed row right) → degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  classical
  let Shape := Row × Bool × Fin 5 × Fin 5
  choose degree cut using fun q : Shape => gridChartFibreDropOfEstimate T θ model μ cap H J balance hH hJ bp
    (w q.1) (heightRange q.1) (cutoff q.1) slot q.2.1 q.2.2.1 q.2.2.2 (allowed q.1 q.2.1) (sequence q.1 q.2.1)
  refine ⟨(Finset.univ : Finset Shape).sup degree,?_⟩
  filter_upwards [eventually_all.mpr cut] with X atX
  intro row right l b p good room
  let q : Shape := (row,right,l,b)
  exact atX q p good ((Finset.le_sup (f := degree) (mem_univ q)).trans room)


theorem gridChartFibreDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) (slot : Fin 5)
    (allowed : LowMiddleWindowRow → Bool → ℕ → ℝ → Prop)
    (sequence : ∀ row right, FibreWindowSequenceEstimate T θ row slot right (allowed row right)) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5)
        (p : GridChartFibreCase T θ μ cap H J balance row slot right l b X),
        gridChartFibreCaseAllows p (allowed row right) → degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  classical
  let code : LowMiddleWindowRow → Option (Fin 9) := fun
    | .low => none
    | .middle i => some i
  let _ : Finite LowMiddleWindowRow := Finite.of_injective code (by
    intro a b h
    cases a <;> cases b <;> simp_all [code])
  let _ : Fintype LowMiddleWindowRow := Fintype.ofFinite _
  exact gridChartFibreDropForWindows T θ model μ cap H J balance hH hJ bp slot (fun _ => 0.15605)
    windowParentRowContains (fun row η j => windowParentRowExponents row η j slot) allowed sequence

private theorem fibreSurfaceWindowSequenceEstimate {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (row : LowMiddleWindowRow) (right : Bool) :
    FibreWindowSequenceEstimate T θ row 2 right (fun _ _ => True) := by
  intro A₀ B₀ hA hB roots C₀ one F field algebra D e ep d vol dim mixed projected base M X η j
    large mesh window _
  exact fibreSurfaceSequenceBudget T θ hA hB one row right F D e ep d vol dim mixed projected
    base M X η j large mesh window

/-- The surface-base cut at one row and pair of axes. -/
theorem gridChartFibreSurfaceDropAt {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance)
    (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ p : GridChartFibreSurfaceCase T θ μ cap H J balance row right l b X,
        degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  obtain ⟨D,cut⟩ := gridChartFibreDropAt T θ model μ cap H J balance hH hJ bp 2 row right l b
    (fun _ _ => True) (fibreSurfaceWindowSequenceEstimate T θ row right)
  exact ⟨D,cut.mono (fun _ atX p => atX p (fun _ _ => trivial))⟩

/-- The surface-base cut with one degree for all rows and axes. -/
theorem gridChartFibreSurfaceDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hH : 0 < H) (hJ : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ (row : LowMiddleWindowRow) (right : Bool) (l b : Fin 5)
        (p : GridChartFibreSurfaceCase T θ μ cap H J balance row right l b X),
        degree ≤ p.tree.degree p.stage →
        gridChartStrictChild p.tree p.centre p.stage p.parent p.V p.blocks := by
  obtain ⟨D,cut⟩ := gridChartFibreDrop T θ model μ cap H J balance hH hJ bp 2
    (fun _ _ _ _ => True) (fibreSurfaceWindowSequenceEstimate T θ)
  exact ⟨D,cut.mono (fun _ atX row right l b p => atX row right l b p (fun _ _ => trivial))⟩

end
end SquareFreeQuintic
