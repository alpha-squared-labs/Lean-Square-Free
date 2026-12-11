/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fourfolds.LaterFourfoldBudget
public import SquareFreeQuintic.Geometry.Cones.Sections.FourfoldEquation
public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldWindowSection

/-! The later fourfold comparisons applied to the original cumulative classes. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree Set
open scoped NumberField Topology
noncomputable section
universe u

/-- At each later grid width, a common degree cutoff and starting scale
work throughout the closed height interval and for every moving equation
of the indicated bidegree. -/
theorem laterFourfoldWindowSections {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (row : LaterWindowRow) (l s : ℕ) (pos : 0 < l+s)
    (H J B : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B) (left right : Fin 5) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ laterWindowInterval row,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → ∀ P : BiPoly 5, sectionEquation Z (Function.Embedding.refl _) P l s →
      pairedClassSampleSection T θ Z 4 2 3 m η η (laterWindowGridWidth row) (laterFourfoldCutoff row η)
        H J B X left right := by
  let w := laterWindowGridWidth row
  let D := laterFourfoldContact w l s
  let V := fourfoldVolume l s 1 (3/2)
  let γ := filtrationMean (fourfoldVolume l s) (3/2)
  let ρ := laterFourfoldCutoff row
  have widths : 1/8 ≤ w ∧ w ≤ 1/5 := by cases row <;> norm_num [w,laterWindowGridWidth]
  have wp : 0 < w := by linarith only [widths.1]
  have dp : 0 < D := laterFourfoldContact_pos w wp l s pos
  have compact : IsCompact (laterWindowInterval row) := by cases row <;> exact isCompact_Icc
  have cont : Continuous ρ := by
    cases row
    · change Continuous (fun _ : ℝ => (0.063975:ℝ))
      exact continuous_const
    · change Continuous (fun _ : ℝ => (0.064:ℝ))
      exact continuous_const
    · change Continuous (fun y : ℝ => 0.077-0.100*(y-5/3))
      fun_prop
  let cut (_ : Unit) (m : ℕ) (X y : ℝ) :=
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → ∀ P : BiPoly 5, sectionEquation Z (Function.Embedding.refl _) P l s →
      pairedClassSampleSection T θ Z 4 2 3 m y y w (ρ y) H J B X left right
  obtain ⟨_,uniform⟩ := compactWindowParameterChoice compact cut (by
    intro x hx
    let G (d : ℝ) := jointThreshold 4 V ((x+d+(3/2)*(5-2*(x-d)))/5) 0 γ w D
    have continuous : Continuous G := by dsimp [G,jointThreshold]; fun_prop
    obtain ⟨r,lower,upper⟩ := exists_between (laterFourfoldThreshold row x hx l s pos γ)
    have near : {d | G d < r} ∈ 𝓝 0 := (isOpen_lt continuous continuous_const).mem_nhds (by
      change G 0 < r
      simpa only [G,add_zero,sub_zero] using lower)
    obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp near
    let d := ε/2
    have padded : G d < r := ball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos ep)]
      exact half_lt_self ep)
    let U := Ioo (x-d) (x+d) ∩ {y | r < ρ y}
    have openAt : U ∈ 𝓝 x := inter_mem (Ioo_mem_nhds (by dsimp [d]; linarith) (by dsimp [d]; linarith))
      ((isOpen_lt continuous_const cont).mem_nhds upper)
    let h : ℝ := (x+d+(3/2)*(5-2*(x-d)))/5
    have strict : jointThreshold 4 V h 0 γ w D < r := padded
    refine ⟨(),U,openAt,?_⟩
    filter_upwards [fourfoldWindowSectionsAt.{u} T θ model l s pos 2 3 (by decide) (by decide)
      h w D r H J B wp dp hp jp bp left right (laterFourfoldLayerWeight w widths.1 widths.2 l s)
      (by simpa using strict)] with m atDegree
    filter_upwards [atDegree,eventually_ge_atTop (1:ℝ)] with X actual hX y hy F _ _ Z roots P eqn
    apply pairedClassSampleSectionMono T θ Z 4 2 3 m (x+d) (x-d) y y w r (ρ y) H J B X left right
      hX hp.le jp.le hy.1.2.le hy.1.1.le hy.2.le
    exact actual (x+d) (x-d) (le_of_eq (by norm_num [h])) F Z roots P eqn)
  filter_upwards [uniform] with m atDegree
  filter_upwards [atDegree] with X actual η mem
  exact actual ⟨η,mem⟩

/-- The later fourfold section cuts the parent on the same original
cumulative class as the fivefold cut. The degree and the starting scale
are fixed using the bound on the current parent's affine degree. -/
theorem gridChartLaterFourfoldDrop {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (μ cap : ℕ) (H J balance : ℝ) (hp : 0<H) (jp : 0<J) (bp : 0<balance) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (row : LaterWindowRow) (η j : ℝ), η ∈ laterWindowInterval row →
      ∀ (M : ℕ), X^(laterWindowGridWidth row) ≤ (M:ℝ) → ∀ (left right : Fin 5)
      {ι : Type} {d r : ℕ} (G : GridChartTree ι d) (_box : GridChartBalancedBox T G θ μ M X η H J balance left right)
      (i : ℕ) (u : G.box) (C : GridChartPiece) [C.1.IsPrime] (V : Submodule ℂ (Fin d → ℂ))
      (blocks : Fin r → Finset ℕ), degree ≤ G.degree i → gridTreeDegree G i ≤ cap →
      gridChartStateAt G i u (some C,V) → affineDimension C.1=4 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i → ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=P) →
      ∀ (bad : ℤ), gridChartGoodAway G u (some C,V) bad →
      ∀ S ⊆ cumulativeBlockPrimes blocks i, (∀ p∈S,p.Prime) → (∀ p∈S,¬(p:ℤ)∣bad) →
      X^(laterWindowExponents row η j 3) ≤ ((∏ p∈S,p:ℕ):ℝ) →
      ∀ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)),
      (∀ k, D.θ k=T.σ k (θ:K)) → GridChartBranchCoordinates T G C left right D →
      gridChartStrictChild G u i C V blocks := by
  classical
  let Deg := {q : Fin (16*cap+1) × Fin (16*cap+1) // 0 < q.1.val+q.2.val}
  let _ : Fintype Deg := Fintype.ofFinite _
  have cuts (row : LaterWindowRow) (a b : Fin 5) (q : Deg) :=
    laterFourfoldWindowSections.{0} T θ model row q.val.1.val q.val.2.val q.property H J balance hp jp bp a b
  obtain ⟨m,byDegree⟩ := (eventually_all.mpr fun row => eventually_all.mpr fun a =>
    eventually_all.mpr fun b => eventually_all.mpr (cuts row a b)).exists
  refine ⟨m*2+m*3,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (fun row => eventually_all.mpr (fun a =>
    eventually_all.mpr (fun b => eventually_all.mpr (byDegree row a b))))] with X hX atScale
  intro row η j mem M mesh left right ι d r G box i u C prime V blocks room capParent state dim spanCols
    bad good S subset primes cop prod D roots coords
  have tr : Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)) = 4 := by
    simpa only [dim,Nat.cast_ofNat] using gridParentDimension C.1
  obtain ⟨l,s,P,pos,eqn⟩ := fourfoldSectionEquation D tr
  have affine : affineDegree C.1 ≤ cap := by
    obtain ⟨C',eq,_,_,degree,_,_,_⟩ := state
    obtain rfl := Option.some.inj eq
    exact degree.trans (by exact_mod_cast capParent)
  obtain ⟨δ,mixed,vol⟩ := gridChartBranchMixedDegrees C D coords dim affine
  have bounded := fourfoldSectionDegreeBound D eqn mixed (show mixedVolume 4 δ 1 1 ≤ ((16*cap:ℕ):ℝ) from vol)
  let q : Deg := ⟨(⟨l,by omega⟩,⟨s,by omega⟩),pos⟩
  have cut : pairedClassSampleSection T θ D 4 2 3 m η η (laterWindowGridWidth row)
      (laterFourfoldCutoff row η) H J balance X left right :=
    atScale row left right q η mem _ D roots P eqn
  have budget := (Real.rpow_le_rpow_of_exponent_le hX (laterFourfoldCutoff_le row η j)).trans prod
  exact gridChartPairedSampleDrop box bp mesh u i C V blocks state spanCols dim room bad good
    S subset primes cop budget D coords cut

end
end SquareFreeQuintic
