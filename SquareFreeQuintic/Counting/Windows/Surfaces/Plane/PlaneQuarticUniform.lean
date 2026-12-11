/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneQuarticWindowSection
public import SquareFreeQuintic.Determinant.Plane.PlaneMenuCover
public import SquareFreeQuintic.Determinant.Plane.PlaneBranchColumns
public import SquareFreeQuintic.Counting.Windows.Surfaces.LeftSurfaceWindowCut

/-! Section degrees uniform in the four fixed plane rows. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- A cut of bidegree (2n,n) on an integral branch can be placed in any
higher bidegree (2m,m), preserving every zero and generic nonvanishing. -/
theorem planeWindowRaiseDegree {K : Type} {F : Type*} [Field K] [NumberField K] [Field F] [Algebra ℂ F]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (D : Branch F) {n m : ℕ} (degreeLE : n ≤ m)
    (hi lo w ρ H J B X : ℝ) (l b : Fin 5) :
    pairedClassSampleSection T θ D 2 2 1 n hi lo w ρ H J B X l b →
    pairedClassSampleSection T θ D 2 2 1 m hi lo w ρ H J B X l b := by
  intro cut S prime prod N base pts same regular mesh μ n₀ α₀ β₀ size range valid axis pivot t α β
    data pivots cells points heights s g ra rb
  obtain ⟨Q,deg,live,zero⟩ := cut S prime prod base pts same regular mesh μ n₀ α₀ β₀ size range valid axis pivot t α β
    data pivots cells points heights s g ra rb
  let h := m-n
  let fac := productCoordinate (h := 5) 0
  refine ⟨fac^h*Q,?_,?_,fun i => by rw [map_mul,zero,mul_zero]⟩
  · have pref : IsWeightedHomogeneous coneBlockWeight fac ((2,1) : ℤ × ℤ) :=
      ((isWeightedHomogeneous_X ℂ coneBlockWeight (.inl 0)).pow 2).mul (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr 0))
    have degree := (pref.pow h).mul ((bidegree_iff_coneWeight Q).mp deg : IsWeightedHomogeneous _ _ _)
    apply (bidegree_iff_coneWeight _).mpr
    change IsWeightedHomogeneous _ _ _
    convert degree using 1
    ext <;> simp [h] <;> omega
  · let axis := Function.Embedding.refl (Fin 5)
    let ev := eval₂Hom (C.comp (algebraMap ℂ F)) (Sum.elim (fun i => C (D.a i)*MvPolynomial.X false)
      (fun i => C (D.b i)*MvPolynomial.X true))
    have nz : ev fac ≠ 0 := by
      simp only [fac,productCoordinate,map_mul,map_pow,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,ev]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (C_ne_zero.mpr (D.unitCoords 0).1) (MvPolynomial.X_ne_zero _)))
        (mul_ne_zero (C_ne_zero.mpr (D.unitCoords 0).2) (MvPolynomial.X_ne_zero _))
    change ev (fac^h*Q)≠0
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ nz) live

/-- A finite collection of independent full-coordinate lists suffices on
all moving branches in a given fixed row. The left forms have degree one
and all five residual forms have degree at most eleven. -/
theorem planeFixedFiniteMenus (r : Fin 4) (θ : Fin 5 → ℂ) :
    ∃ S : Finset (PlaneFixedMenu r), ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
      D.θ=θ → fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 →
      ∀ p : PlaneBranchPencilModel D, planeRowMatches r p.l p.v →
      ∃ E ∈ S, LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (planeFixedMenuColumns θ E i)) := by
  classical
  obtain ⟨S,cover⟩ := boundedPlaneColumnFiniteCover 11 (PlaneFixedMenu.count (r := r)) (planeFixedMenuColumns θ)
  refine ⟨S,fun F _ _ D roots full d mixed unit p fits => ?_⟩
  obtain ⟨linear,fixed,_⟩ := planeUnitBranchPresentation D full p
  obtain ⟨degree,net⟩ := planeUnitBranchMixedDegree D full mixed unit p
  have upper : planeFixedDegree r≤5 := by fin_cases r <;> decide
  have ll := fits.1.le.trans upper
  have bound : (planeBranchNet p 0).totalDegree≤11 := by omega
  let a (i : Fin 5) : restrictTotalDegree (Fin 3) ℂ 11 :=
    ⟨_,homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℂ (by decide : 1≤11) (linear i)⟩
  let b (i : Fin 5) : restrictTotalDegree (Fin 3) ℂ 11 :=
    ⟨_,homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℂ bound (fixed i)⟩
  let coord := Sum.elim a b
  have iden : (fun j => (coord j).val)=Sum.elim (planeCoordinateForm p.chart) (planeBranchNet p) := by
    funext j; cases j <;> rfl
  have rank (E : PlaneFixedMenu r) : LinearIndependent ℂ (fun i => aeval (fun j => (coord j).val) (planeFixedMenuColumns θ E i)) ↔
      LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (planeFixedMenuColumns θ E i)) := by
    rw [iden]
    exact planeUnitBranchColumnIndependence D full p _ (fun i => filteredSectionDegree θ 0 1 _ (E.admissible i))
  obtain ⟨_,E,_,basis⟩ := (planeFixedBranchMenus D full d mixed unit p r fits).exists
  rw [roots] at basis
  obtain ⟨M,hm,ind⟩ := cover coord ⟨E,(rank E).mpr basis⟩
  exact ⟨M,hm,(rank M).mp ind⟩

/-- At fixed roots a finite set of admissible column families covers all
moving quartic branches. Both the generic coefficient test and the strict
numeric margin use the original five pairs of coordinates. -/
theorem planeQuarticFiniteMenus (θ : Fin 5 → ℂ) :
    ∃ S : Finset PlaneQuarticMenu, ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
      D.θ=θ → fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → d 1=6 →
      ∃ E ∈ S, LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (planeQuarticMenuColumns θ E i)) := by
  obtain ⟨S,cover⟩ := planeFixedFiniteMenus.{u} 1 θ
  refine ⟨S,fun F _ _ D roots full d mix unit six => ?_⟩
  obtain ⟨p⟩ := planeUnitBranchModel D full mix unit
  obtain ⟨deg,order⟩ := (planeUnitQuarticMixedCriterion D full mix unit p).1.mp six
  exact cover F D roots full d mix unit p ⟨deg,fun _ => order.ge,by intro bad; norm_num at bad⟩

/-- Uniform good-class cuts in any of the four fixed plane rows. -/
theorem planeFixedUniformSection {K : Type} [Field K] [NumberField K] (r : Fin 4) (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ρ : ℝ, 0.0837≤ρ →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 →
      ∀ p : PlaneBranchPencilModel D, planeRowMatches r p.l p.v →
      pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 ρ H J C₀ X l b := by
  classical
  obtain ⟨S,cover⟩ := planeFixedFiniteMenus.{u} r (fun i => T.σ i (θ:K))
  have scales (E : PlaneFixedMenu r) := planeFixedFiniteSection.{u} E.positive r T θ model l b C₀ H J cp hp jp E.columns E.admissible E.margin
  filter_upwards [eventually_ge_atTop (S.sup (PlaneFixedMenu.degree (r := r)))] with m lower
  filter_upwards [(eventually_all_finset S).mpr (fun E _ => scales E),eventually_ge_atTop (1:ℝ)] with X cuts big η ρ exponent F _ _ D roots full d mix unit p fits
  obtain ⟨E,mem,basis⟩ := cover F D (funext roots) full d mix unit p fits
  rw [←funext roots] at basis
  apply pairedClassSampleSectionMono T θ D 2 2 1 m η η η η _ 0.0837 ρ H J C₀ X l b big hp.le jp.le le_rfl le_rfl exponent
  apply planeWindowRaiseDegree T θ D ((Finset.le_sup mem).trans lower)
  exact cuts E mem η F D roots full p fits basis

/-- For every sufficiently large common degree and then scale,
the actual quartic good-class section works for every moving
branch, height and prime exponent at or above the threshold. -/
theorem planeQuarticUniformSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ρ : ℝ, 0.0837≤ρ →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → d 1=6 →
      pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 ρ H J C₀ X l b := by
  filter_upwards [planeFixedUniformSection.{u} 1 T θ model l b C₀ H J cp hp jp] with m atM
  filter_upwards [atM] with X cuts η ρ exponent F _ _ D roots full d mix unit six
  obtain ⟨p⟩ := planeUnitBranchModel D full mix unit
  obtain ⟨deg,order⟩ := (planeUnitQuarticMixedCriterion D full mix unit p).1.mp six
  exact cuts η ρ exponent F D roots full d mix unit p ⟨deg,fun _ => order.ge,by intro bad; norm_num at bad⟩

/-- The low and middle surface stages include all nonnegative grid layers
of the exceptional quartic row, including their common endpoint. -/
theorem planeQuarticWindowStages {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Set.Icc (1:ℝ) 1.485, ∀ j : ℝ, 0≤j →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → d 1=6 →
      let cut := fun ρ => pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 ρ H J C₀ X l b
      (η≤1.2501 → cut (lowWindowLayerExponents η j 1)) ∧
      (1.2501≤η → ∀ k : Fin 9, cut (middleWindowLayerExponents (middleWindowRows k) η j 1)) := by
  filter_upwards [planeQuarticUniformSection.{u} T θ model l b C₀ H J cp hp jp] with m deg
  filter_upwards [deg] with X cuts η _ j hj F _ _ D roots full d mix unit six
  exact ⟨fun _ => cuts η _ (leftSurfaceLayerCutoffs η j hj (middleWindowRows 0)).1 F D roots full d mix unit six,
    fun _ k => cuts η _ (leftSurfaceLayerCutoffs η j hj (middleWindowRows k)).2 F D roots full d mix unit six⟩

/-- All four fixed plane types of the low and middle surface stages have
one common degree and scale cutoff. The exponent includes every nonnegative
grid layer and both windows apply at their common endpoint. -/
theorem planeFixedWindowStages {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η ∈ Set.Icc (1:ℝ) 1.485, ∀ j : ℝ, 0≤j →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 →
      ∀ p : PlaneBranchPencilModel D, p.l≤5 →
      let cut := fun ρ => pairedClassSampleSection T θ D 2 2 1 m η η 0.15605 ρ H J C₀ X l b
      (η≤1.2501 → cut (lowWindowLayerExponents η j 1)) ∧
      (1.2501≤η → ∀ k : Fin 9, cut (middleWindowLayerExponents (middleWindowRows k) η j 1)) := by
  filter_upwards [eventually_all.mpr (fun r => planeFixedUniformSection.{u} r T θ model l b C₀ H J cp hp jp)] with m degrees
  filter_upwards [eventually_all.mpr degrees] with X rows η _ j hj F _ _ D roots full d mix unit p upper
  have low := (planeUnitBranchDegrees D full p).2.2.2.2.2
  have choose : ∃ r,planeRowMatches r p.l p.v := by
    rcases (show p.l=3 ∨ p.l=4 ∨ p.l=5 by omega) with eqn|eqn|eqn
    · exact ⟨0,eqn,by intro bad; norm_num at bad,by intro bad; norm_num at bad⟩
    · by_cases high : 2≤p.v
      · exact ⟨1,eqn,fun _ => high,by intro bad; norm_num at bad⟩
      · exact ⟨2,eqn,by intro bad; norm_num at bad,fun _ => by omega⟩
    · exact ⟨3,eqn,by intro bad; norm_num at bad,by intro bad; norm_num at bad⟩
  obtain ⟨r,matchRow⟩ := choose
  exact ⟨fun _ => rows r η _ (leftSurfaceLayerCutoffs η j hj (middleWindowRows 0)).1 F D roots full d mix unit p matchRow,
    fun _ k => rows r η _ (leftSurfaceLayerCutoffs η j hj (middleWindowRows k)).2 F D roots full d mix unit p matchRow⟩


end
end SquareFreeQuintic
