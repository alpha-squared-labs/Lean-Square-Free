/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.FourfoldEquation
public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldWindowSection
public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow

/-! The two windows' four-dimensional cut on the actual counting tree. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Both windows budget at least the four-dimensional cutoff, including
the cumulative threshold used for the low window. -/
theorem windowParentFourfoldLowerBound (row : LowMiddleWindowRow) (η j : ℝ) :
    0.061 ≤ windowParentRowExponents row η j 3 := by
  cases row with
  | low =>
    change (0.061:ℝ) ≤ if η≤1.16 then max 0.061 (0.0676-0.047*(1.16-η)) else 0.06825
    split_ifs
    · exact le_max_left ..
    · norm_num
  | middle k => exact le_rfl

/-- The half-ray cut applies to each actual four-dimensional parent.
The bidegree menu is bounded by the current affine degree. The
same section degree and starting scale work for all parents. -/
theorem gridChartFourfoldDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (η j : ℝ) (row : LowMiddleWindowRow),
      ∀ (M : ℕ), X^(0.15605:ℝ) ≤ (M:ℝ) → ∀ (left right : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance left right)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=4 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(windowParentRowExponents row η j 3) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → GridChartBranchCoordinates T G C left right D →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Deg := {q : Fin (16*cap+1) × Fin (16*cap+1) // 0 < q.1.val+q.2.val}
  let _ : Fintype Deg := Fintype.ofFinite _
  have cuts (a b : Fin 5) (q : Deg) :=
    fourfoldWindowSections.{0} T θ model q.val.1.val q.val.2.val q.property H J balance hp jp bp a b
  obtain ⟨m,byDegree⟩ := (eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr (cuts a b)).exists
  refine ⟨m*2+m*1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun a => eventually_all.mpr (fun b =>
    eventually_all.mpr (byDegree a b)))] with X hX atScale
  intro η j row M mesh left right ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots coords
  have tr : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)) = 4 := by
    simpa only [dim,Nat.cast_ofNat] using gridParentDimension C.1
  obtain ⟨l,s,P,pos,eqn⟩ := fourfoldSectionEquation D tr
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have volume : mixedVolume 4 δ 1 1 ≤ ((16*cap:ℕ):ℝ) := vol
  have bounded := fourfoldSectionDegreeBound D eqn mixed volume
  let q : Deg := ⟨(⟨l,by omega⟩,⟨s,by omega⟩),pos⟩
  have cut : pairedClassSampleSection T θ D 4 2 1 m η η 0.15605 0.061 H J balance X left right :=
    atScale left right q η _ D roots P eqn
  have budget := (Real.rpow_le_rpow_of_exponent_le hX (windowParentFourfoldLowerBound row η j)).trans prod
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim room bad good
    S subset primes cop budget D coords cut

end
end SquareFreeQuintic
