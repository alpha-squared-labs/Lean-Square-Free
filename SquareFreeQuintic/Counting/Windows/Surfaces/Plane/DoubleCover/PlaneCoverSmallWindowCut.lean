/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverSampleMenus
public import SquareFreeQuintic.Counting.Windows.Surfaces.LeftSurfaceWindowCut
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic

open Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The four small plane double-cover rows give proper sections
on the original samples of every good class. Their degrees
and starting scale are uniform over all grid layers. -/
theorem planeDoubleCoverSmallWindowCut {K : Type} [Field K] [NumberField K]
    (bound : ℕ) (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (C₀ H J : ℝ) (cp : 0 < C₀) (hp : 0 < H) (jp : 0 < J) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η j : ℝ, 0 ≤ j →
      ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 →
      projectedDegree D.a 2 1 → mixedVolume 2 d 1 1 ≤ bound →
      (∀ _m : PlaneSectionChart D 2 2, η ≤ 1.2501 →
        ∃ m ≤ degree, pairedClassSampleSection T θ D 2 10 3 m η η 0.15605 (lowWindowLayerExponents η j 1) H J C₀ X l b) ∧
      (1.2501 ≤ η → ∀ k : Fin 9, ∀ leftDegree : ℕ, 2 ≤ leftDegree → leftDegree ≤ 4 → PlaneSectionChart D leftDegree 2 →
        ∃ m ≤ degree, pairedClassSampleSection T θ D 2 2 1 m η η 0.15605
          (middleWindowLayerExponents (middleWindowRows k) η j 1) H J C₀ X l b) := by
  let w : ℝ := 0.15605
  have row2 : planeCoverAnalyticRow 2 w (6*w) (7*w) := Or.inl ⟨rfl,rfl,rfl⟩
  have row3 : planeCoverAnalyticRow 3 w (6*w) (9*w) := Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  have row4 : planeCoverAnalyticRow 4 w (5*w) (10*w) := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  have wp : 0 < w := by norm_num [w]
  have time6 : 0 < 6*w ∧ 6*w ≤ 1 := by norm_num [w]
  have time5 : 0 < 5*w ∧ 5*w ≤ 1 := by norm_num [w]
  let sectionForRow := planeDoubleCoverSampleSections bound T θ model l b C₀ H J cp hp jp
  obtain ⟨n₀,low⟩ := sectionForRow 10 3 2 (by decide) (by decide) 0.400008 w _ _ wp time6.1 time6.2 row2
    (fun F _ _ D full d mixed left plane chart => by
      have h := (planeDoubleCoverLowBudget D full mixed left plane chart.idx chart.sectionEq 1.2501 le_rfl).2.2
      convert h using 1; norm_num [w])
  have middleHeight (η : ℝ) : (2:ℝ)*(η/5)+1*((5-2*η)/5) ≤ 2*(1/2) := by linarith
  obtain ⟨n₂,mid2⟩ := sectionForRow 2 1 2 (by decide) (by decide) (1/2) w _ _ wp time6.1 time6.2 row2
    (fun F _ _ D full d mixed left plane chart => by
      have h := ((planeDoubleCoverMiddleBudgets D full mixed left plane chart.idx chart.sectionEq).1 rfl).2
      simpa only [Nat.cast_one,Nat.cast_ofNat,w] using h)
  obtain ⟨n₃,mid3⟩ := sectionForRow 2 1 3 (by decide) (by decide) (1/2) w _ _ wp time6.1 time6.2 row3
    (fun F _ _ D full d mixed left plane chart => by
      have h := ((planeDoubleCoverMiddleBudgets D full mixed left plane chart.idx chart.sectionEq).2.1 rfl).2
      simpa only [Nat.cast_one,Nat.cast_ofNat,w] using h)
  obtain ⟨n₄,mid4⟩ := sectionForRow 2 1 4 (by decide) (by decide) (1/2) w _ _ wp time5.1 time5.2 row4
    (fun F _ _ D full d mixed left plane chart => by
      have h := ((planeDoubleCoverMiddleBudgets D full mixed left plane chart.idx chart.sectionEq).2.2.1 rfl).2
      simpa only [Nat.cast_one,Nat.cast_ofNat,w] using h)
  refine ⟨max (max n₀ n₂) (max n₃ n₄),?_⟩
  filter_upwards [low,mid2,mid3,mid4] with X low mid2 mid3 mid4 η j hj F _ _ D roots full d mixed left plane cap
  refine ⟨fun chart upper => ?_,fun _ k leftDegree lo hi chart => ?_⟩
  · have height : (10:ℝ)*(η/5)+3*((5-2*η)/5) ≤ 10*0.400008 := by linarith
    have primes := (leftSurfaceLayerCutoffs η j hj (middleWindowRows 0)).1
    obtain ⟨m,hm,cut⟩ := low η _ (by simpa only [Nat.cast_ofNat] using height) primes F D roots full d mixed left plane cap chart
    exact ⟨m,hm.trans ((le_max_left ..).trans (le_max_left ..)),cut⟩
  · have height : ((2:ℕ):ℝ)*(η/5)+((1:ℕ):ℝ)*((5-2*η)/5) ≤ ((2:ℕ):ℝ)*(1/2) := by
      simpa only [Nat.cast_ofNat,Nat.cast_one] using middleHeight η
    have primes := (leftSurfaceLayerCutoffs η j hj (middleWindowRows k)).2
    interval_cases leftDegree
    · obtain ⟨m,hm,cut⟩ := mid2 η _ height primes F D roots full d mixed left plane cap chart
      exact ⟨m,hm.trans ((le_max_right ..).trans (le_max_left ..)),cut⟩
    · obtain ⟨m,hm,cut⟩ := mid3 η _ height primes F D roots full d mixed left plane cap chart
      exact ⟨m,hm.trans ((le_max_left ..).trans (le_max_right ..)),cut⟩
    · obtain ⟨m,hm,cut⟩ := mid4 η _ height primes F D roots full d mixed left plane cap chart
      exact ⟨m,hm.trans ((le_max_right ..).trans (le_max_right ..)),cut⟩

end
end SquareFreeQuintic
