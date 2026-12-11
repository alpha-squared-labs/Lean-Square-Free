/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fivefolds.AmbientWindowRows
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection

/-! Cutting the actual five-dimensional parent in the two windows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private def ambientParentParameters : Bool ⊕ Fin 9 → ℕ × ℕ × ℝ
  | .inl false => (3,1,0)
  | .inl true => (2,1,1/10)
  | .inr i =>
    let a : Fin 9 → ℕ := ![20,5,5,25,500,100,4,6,12]
    let b : Fin 9 → ℕ := ![11,3,3,16,337,71,3,5,11]
    (a i,b i,(middleWindowRows i).ξFive)

private def ambientParentRange : Bool ⊕ Fin 9 → Set ℝ
  | .inl false => Set.Icc 1 1.16
  | .inl true => Set.Icc 1.16 1.2501
  | .inr i => Set.Icc (middleWindowRows i).lo (middleWindowRows i).hi

private def ambientParentExponent : Bool ⊕ Fin 9 → ℝ → ℝ
  | .inl false => fun η => max 0.061 (0.0676-0.047*(1.16-η))
  | .inl true => fun _ => 0.06825
  | .inr i => middleFiveExponent (middleWindowRows i).tFive (middleWindowRows i).ξFive

private theorem ambientParentParametersValid (i : Bool ⊕ Fin 9) :
    let p := ambientParentParameters i
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 := by
  rcases i with i | i
  · cases i <;> norm_num [ambientParentParameters]
  · fin_cases i <;> norm_num [ambientParentParameters,middleWindowRows]

private theorem ambientParentThreshold (i : Bool ⊕ Fin 9) (η : ℝ) (mem : η ∈ ambientParentRange i) :
    let p := ambientParentParameters i
    let t := (p.2.1:ℝ)/p.1
    ambientThreshold t ((η+t*(5-2*η))/5) p.2.2 0.15605 < ambientParentExponent i η := by
  rcases i with up | i
  · cases up
    · have le : η ≤ 1.16 := mem.2
      simpa only [ambientParentParameters,ambientParentExponent,Nat.cast_one,Nat.cast_ofNat] using
        (ambientLowThirdThreshold η le).trans_le (le_max_right (0.061:ℝ) _)
    · simpa only [ambientParentParameters,ambientParentExponent,Nat.cast_one,Nat.cast_ofNat] using ambientLowHalfThreshold η
  · have ray : ((ambientParentParameters (.inr i)).2.1:ℝ)/(ambientParentParameters (.inr i)).1 =
        (middleWindowRows i).tFive := by
      fin_cases i <;> norm_num [ambientParentParameters,middleWindowRows]
    dsimp only
    rw [ray]
    change ambientThreshold (middleWindowRows i).tFive
      ((η+(middleWindowRows i).tFive*(5-2*η))/5) (middleWindowRows i).ξFive 0.15605 <
        middleFiveExponent (middleWindowRows i).tFive (middleWindowRows i).ξFive η
    rw [middleFiveExponent]
    exact lt_add_of_pos_right _ (by norm_num)

private theorem ambientParentSelection (row : LowMiddleWindowRow) (η j : ℝ)
    (mem : windowParentRowContains row η) :
    ∃ k : Bool ⊕ Fin 9, η ∈ ambientParentRange k ∧
      ambientParentExponent k η = windowParentRowExponents row η j 4 := by
  cases row with
  | low =>
    by_cases left : η ≤ 1.16
    · exact ⟨.inl false,⟨mem.1,left⟩,by simp [ambientParentExponent,windowParentRowExponents,lowWindowLayerExponents,left]⟩
    · exact ⟨.inl true,⟨le_of_not_ge left,mem.2⟩,by simp [ambientParentExponent,windowParentRowExponents,lowWindowLayerExponents,left]⟩
  | middle i =>
    exact ⟨.inr i,mem,rfl⟩

/-- Every actual five-dimensional parent from the low or middle
window drops at its stated cumulative good-prime budget. A
single degree bound and starting scale work for all its rows. -/
theorem gridChartFivefoldDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow), windowParentRowContains row η →
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (left right : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance left right)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=5 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j 4) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → GridChartBranchCoordinates T G C left right D →
      gridChartStrictChild G u i C V blocks := by
  classical
  have cuts (k : Bool ⊕ Fin 9) (l b : Fin 5) :
      ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ ambientParentRange k,
        ambientWindowDegreeCut.{0} T θ (ambientParentParameters k).1 (ambientParentParameters k).2.1
          m η η 0.15605 (ambientParentExponent k η) H J balance X l b := by
    let p := ambientParentParameters k
    obtain ⟨ap,sp,xn,xs⟩ := ambientParentParametersValid k
    have compact : IsCompact (ambientParentRange k) := by
      rcases k with up | k
      · cases up <;> exact isCompact_Icc
      · exact isCompact_Icc
    have continuous : Continuous (ambientParentExponent k) := by
      rcases k with up | k
      · cases up <;> dsimp [ambientParentExponent] <;> fun_prop
      · change Continuous (fun η : ℝ => middleFiveExponent (middleWindowRows k).tFive (middleWindowRows k).ξFive η)
        unfold middleFiveExponent ambientThreshold
        fun_prop
    exact ambientWindowCompactCut T θ model p.1 p.2.1 ap sp p.2.2 0.15605 H J balance
      xn xs (by norm_num) hp jp bp l b _ compact _ continuous (ambientParentThreshold k)
  obtain ⟨m,atDegree⟩ := (eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr (cuts k l)).exists
  let degree (k : Bool ⊕ Fin 9) := m*(ambientParentParameters k).1+m*(ambientParentParameters k).2.1
  refine ⟨univ.sup degree,?_⟩
  filter_upwards [eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr (atDegree k l)] with
    X atScale η j row range M mesh left right ι d r G box i u C prime V blocks room state dim spanCols
    bad good S subset primes cop prod D roots coords
  obtain ⟨k,krange,exponent⟩ := ambientParentSelection row η j range
  have allowed : degree k ≤ G.degree i := (le_sup (f := degree) (mem_univ k)).trans room
  have tr : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)) = 5 := by
    simpa only [dim,Nat.cast_ofNat] using gridParentDimension C.1
  have cut := atScale k left right η krange _ D roots tr
  rw [exponent] at cut
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim allowed bad good
    S subset primes cop prod D coords cut

end
end SquareFreeQuintic
