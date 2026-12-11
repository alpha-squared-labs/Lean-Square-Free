/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fivefolds.AmbientWindowRows
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.LaterWindowLayerBudget

/-! The first cut on the actual cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

inductive LaterWindowRow
  | centralLeft
  | centralRight
  | rightEndpoint
  deriving DecidableEq

instance laterWindowRowFintype : Fintype LaterWindowRow where
  elems := {.centralLeft,.centralRight,.rightEndpoint}
  complete := by intro row; cases row <;> simp

def laterWindowInterval : LaterWindowRow → Set ℝ
  | .centralLeft => Set.Icc 1.485 1.5
  | .centralRight => Set.Icc 1.5 (5/3)
  | .rightEndpoint => Set.Icc (5/3) 2.10

def laterWindowGridWidth : LaterWindowRow → ℝ
  | .centralLeft => 0.152
  | .centralRight => 0.15
  | .rightEndpoint => 0.125

def laterWindowExponents (row : LaterWindowRow) (η j : ℝ) : Fin 5 → ℝ :=
  match row with
  | .centralLeft => centralLeftLayerExponents j
  | .centralRight => centralRightLayerExponents (η-3/2) j
  | .rightEndpoint => rightEndpointLayerExponents (η-5/3) j

def laterAmbientRay : LaterWindowRow → ℕ × ℕ × ℝ
  | .centralLeft => (1,1,0.07)
  | .centralRight => (1,1,0)
  | .rightEndpoint => (2,3,0)

private theorem fifthRootLower {q v : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) (test : q^5 < v) : q < v^(1/5:ℝ) := by
  rw [one_div,Real.lt_rpow_inv_iff_of_pos hq hv (by norm_num : (0:ℝ) < 5),
    show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
  exact test

private theorem fifthRootUpper {v q : ℝ} (hv : 0 ≤ v) (hq : 0 ≤ q) (test : v < q^5) : v^(1/5:ℝ) < q := by
  rw [one_div,Real.rpow_inv_lt_iff_of_pos hv hq (by norm_num : (0:ℝ) < 5),
    show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
  exact test

private theorem divideByFifthRoot_lt {h v q u : ℝ} (hv : 0 < v) (up : 0 < u)
    (root : q < v^(1/5:ℝ)) (test : h < u*q) : h/v^(1/5:ℝ) < u :=
  (div_lt_iff₀ (Real.rpow_pos_of_pos hv _)).mpr (test.trans (mul_lt_mul_of_pos_left root up))

private theorem ambientWindowAffine (t ξ w η η₀ : ℝ) :
    ambientThreshold t ((η+t*(5-2*η))/5) ξ w =
      ambientThreshold t ((η₀+t*(5-2*η₀))/5) ξ w -
        ((6/25)*(2*t-1)/(ambientVolume 1 t)^(1/5:ℝ))*(η-η₀) := by
  unfold ambientThreshold
  ring

private theorem laterAmbientLeftBase :
    ambientThreshold 1 ((1.4851+2.0302)/5) 0.07 0.152 < 0.063975 := by
  have vol : ambientVolume 1 1=225 := by norm_num [ambientVolume]
  have v := fifthRootLower (q := (2.9541769:ℝ)) (v := (225:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have h := divideByFifthRoot_lt (h := (6/5:ℝ)*((1.4851+2.0302)/5-0.07*(31/270))) (u := (0.282322:ℝ))
    (by norm_num) (by norm_num) v (by norm_num)
  have save := fifthRootLower (q := (0.218359:ℝ)) (v := (0.152:ℝ)^4*(1-0.07)) (by norm_num) (by norm_num) (by norm_num)
  rw [ambientThreshold,ambientMeanAtOne,vol]
  linarith only [h,save]

private theorem laterAmbientCentralBase :
    ambientThreshold 1 ((1.5+1*(5-2*1.5))/5) 0 0.15 < 0.06516 := by
  have vol : ambientVolume 1 1=225 := by norm_num [ambientVolume]
  have v := fifthRootLower (q := (2.9541769:ℝ)) (v := (225:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have h := divideByFifthRoot_lt (h := (6/5:ℝ)*((1.5+1*(5-2*1.5))/5)) (u := (0.284368:ℝ))
    (by norm_num) (by norm_num) v (by norm_num)
  have save := fifthRootLower (q := (0.219216:ℝ)) (v := (0.15:ℝ)^4) (by norm_num) (by norm_num) (by norm_num)
  simp only [ambientThreshold,vol,zero_mul,sub_zero,mul_one] at *
  linarith only [h,save]

private theorem laterAmbientRightBase :
    ambientThreshold (3/2) ((5/3+(3/2)*(5-2*(5/3)))/5) 0 0.125 < 0.077 := by
  have vol : ambientVolume 1 (3/2)=750 := by norm_num [ambientVolume]
  have v := fifthRootLower (q := (3.758:ℝ)) (v := (750:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have h := divideByFifthRoot_lt (h := (6/5:ℝ)*((5/3+(3/2)*(5-2*(5/3)))/5)) (u := (0.26633:ℝ))
    (by norm_num) (by norm_num) v (by norm_num)
  have save := fifthRootLower (q := (0.18946:ℝ)) (v := (0.125:ℝ)^4) (by norm_num) (by norm_num) (by norm_num)
  simp only [ambientThreshold,vol,zero_mul,sub_zero,mul_one] at *
  linarith only [h,save]

/-- The ambient row retains the strict margins on the two central
ranges and the right extension. The actual two block heights
are used, so the comparison also works at the shared endpoints. -/
theorem laterAmbientThreshold (row : LaterWindowRow) (η : ℝ) (mem : η ∈ laterWindowInterval row) :
    let ray := laterAmbientRay row
    let t := (ray.2.1:ℝ)/ray.1
    ambientThreshold t ((η+t*(5-2*η))/5) ray.2.2 (laterWindowGridWidth row) < laterWindowExponents row η 0 4 := by
  cases row with
  | centralLeft =>
    have lo : 1.485 ≤ η := mem.1
    simp only [laterAmbientRay,Nat.cast_one,div_one,one_mul]
    change ambientThreshold 1 ((η+(5-2*η))/5) 0.07 0.152 < 0.063975
    apply lt_of_le_of_lt _ laterAmbientLeftBase
    rw [ambientThreshold,ambientThreshold]
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by norm_num [ambientVolume]) _)
    linarith
  | centralRight =>
    have lo : 1.5 ≤ η := mem.1
    simp only [laterAmbientRay,Nat.cast_one,div_one]
    change ambientThreshold 1 ((η+1*(5-2*η))/5) 0 0.15 < 0.06516-0.081*(η-3/2)
    rw [ambientWindowAffine _ _ _ _ 1.5]
    have vol : ambientVolume 1 1=225 := by norm_num [ambientVolume]
    have upper := fifthRootUpper (v := (225:ℝ)) (q := (80/27:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have slope : (0.081:ℝ) ≤ (6/25)*(2*(1:ℝ)-1)/(ambientVolume 1 1)^(1/5:ℝ) := by
      rw [vol,le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith only [upper]
    linarith only [laterAmbientCentralBase,mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr lo)]
  | rightEndpoint =>
    have lo : 5/3 ≤ η := mem.1
    change ambientThreshold (3/2) ((η+(3/2)*(5-2*η))/5) 0 0.125 < 0.077-0.100*(η-5/3)
    rw [ambientWindowAffine _ _ _ _ (5/3)]
    have vol : ambientVolume 1 (3/2)=750 := by norm_num [ambientVolume]
    have upper := fifthRootUpper (v := (750:ℝ)) (q := (24/5:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have slope : (0.100:ℝ) ≤ (6/25)*(2*(3/2:ℝ)-1)/(ambientVolume 1 (3/2))^(1/5:ℝ) := by
      rw [vol,le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith only [upper]
    linarith only [laterAmbientRightBase,mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr lo)]

/-- The five-dimensional incidence class cuts at the first cumulative prime
threshold. This case of the weighted local expansion used by OpenAI Math
has a bihomogeneous basis filtered by powers of the pencil denominator.
The degree and starting scale precede the grid, the box, and the window parameter. -/
theorem gridChartLaterFivefoldDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ : ℕ) (H J balance : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (row : LaterWindowRow) (η j : ℝ), η ∈ laterWindowInterval row →
      ∀ (M : ℕ), X^(laterWindowGridWidth row)≤(M:ℝ) → ∀ (l b : Fin 5) {ι : Type} {d r : ℕ}
      (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance l b)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree≤G.degree i →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=5 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree≤G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents row η j 4)≤((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k,D.θ k=T.σ k (θ:K)) → GridChartBranchCoordinates T G C l b D →
      gridChartStrictChild G u i C V blocks := by
  let budget (row : LaterWindowRow) (η : ℝ) := laterWindowExponents row η 0 4
  have ready (row : LaterWindowRow) (l b : Fin 5) :
      let p := laterAmbientRay row
      ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ laterWindowInterval row,
        ambientWindowDegreeCut.{0} T θ p.1 p.2.1 m η η (laterWindowGridWidth row) (budget row η) H J balance X l b := by
    let p := laterAmbientRay row
    have h : 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 ∧ 0 < laterWindowGridWidth row := by
      cases row <;> norm_num [p,laterAmbientRay,laterWindowGridWidth]
    have compact : IsCompact (laterWindowInterval row) := by cases row <;> exact isCompact_Icc
    have continuous : Continuous (budget row) := by
      cases row
      · change Continuous (fun _ : ℝ => (0.063975:ℝ)); fun_prop
      · change Continuous (fun η : ℝ => 0.06516-0.081*(η-3/2)); fun_prop
      · change Continuous (fun η : ℝ => 0.077-0.100*(η-5/3)); fun_prop
    exact ambientWindowCompactCut T θ model p.1 p.2.1 h.1 h.2.1 p.2.2 (laterWindowGridWidth row) H J balance
      h.2.2.1 h.2.2.2.1 h.2.2.2.2 hp jp bp l b _ compact _ continuous (laterAmbientThreshold row)
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun row => eventually_all.mpr fun l => eventually_all.mpr (ready row l)).exists
  let degrees (row : LaterWindowRow) := m*(laterAmbientRay row).1+m*(laterAmbientRay row).2.1
  refine ⟨univ.sup degrees,?_⟩
  filter_upwards [eventually_all.mpr fun row => eventually_all.mpr fun l => eventually_all.mpr (atDegree row l)] with X atScale
  intro row η j mem M mesh l b ι d r G box i u C prime V blocks room state dim span bad good S sub primes cop product D roots coords
  have fits : degrees row≤G.degree i := (le_sup (mem_univ row)).trans room
  have rank : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1))=5 := by
    simpa only [dim,Nat.cast_ofNat] using gridParentDimension C.1
  have eq : budget row η=laterWindowExponents row η j 4 := by cases row <;> rfl
  have cut := atScale row l b η mem _ D roots rank
  rw [eq] at cut
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state span dim fits bad good S sub primes cop product D coords cut

end
end SquareFreeQuintic
