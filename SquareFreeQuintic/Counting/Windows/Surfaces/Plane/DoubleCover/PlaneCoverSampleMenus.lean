/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverClassCut
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.DoubleCover.PlaneCoverHorizontalMenus
import all SquareFreeQuintic.Determinant.Columns.BranchFilteredSections
import all SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneQuarticWindowSection
import SquareFreeQuintic.Counting.Windows.Sections.CompactWindowCut
import Mathlib.Tactic

/-! Uniform filtered columns for the small plane double-cover rows. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A list on the specified bidegree ray with the finite good-prime
margin for the whole range of heights. -/
structure PlaneCoverSampleMenu (a b : ℕ) (h w z D₀ : ℝ) where
  degree : ℕ
  count : ℕ
  positive : 0 < count
  columns : Fin count → FilteredSectionIndex 5 (degree*a) (degree*b)
  admissible : ∀ i, columns i ∈ filteredSectionMenu 5 (degree*a) (degree*b)
  margin :
    let c := D₀/(2*z*w^2)
    let saving := (1-z)*(∑ i,(columns i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(count:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(count:ℝ)*(z+2*w+2))
    (count:ℝ)*(degree*a:ℕ)*h-saving < 0.0837*monomialWeight 2 count

private theorem planeCoverSampleRank {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    {A B ℓ : ℕ} (e : Fin ℓ → FilteredSectionIndex 5 A B) :
    LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
      (pairedBoundarySection D.θ 0 1^(e j).1.val*filteredSectionMonomial (e j))) ↔
    LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial (R := ℂ) 1 1 1 1 (e j))) := by
  let c := Units.mk0 (D.θ 0-D.θ 1) (sub_ne_zero.mpr (D.distinct.ne (by decide : (0:Fin 5)≠1)))
  let u (j : Fin ℓ) := c⁻¹^(e j).1.val
  let v (j : Fin ℓ) := aeval (Sum.elim D.a D.b) (shortFilteredPolynomial (R := ℂ) 1 1 1 1 (e j))
  have column (j : Fin ℓ) : aeval (Sum.elim D.a D.b)
      (pairedBoundarySection D.θ 0 1^(e j).1.val*filteredSectionMonomial (e j)) = (u • v) j := by
    rw [filteredSectionEval]
    change _ = u j • v j
    rw [Units.smul_def,Algebra.smul_def,show v j = _ from
      shortFilteredPolynomialEval (algebraMap ℂ F) 1 1 1 1 (e j) D.a D.b]
    simp only [filteredSectionValue,map_one,one_mulVec,pairedBoundarySection,
      productCoordinate,map_mul,map_pow,map_sub,aeval_C,aeval_X,Sum.elim_inl,Sum.elim_inr,
      u,Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val,c,Units.val_mk0,mul_pow]; ring
  simpa only [column,v] using LinearIndependent.units_smul_iff v u

private theorem planeCoverSampleMenuExists {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h w z D₀ : ℝ)
    (wp : 0 < w) (zp : 0 < z) (dp : 0 < D₀)
    (budget : ∀ d : ℕ → ℕ, MixedDegrees D 2 d →
      let t := (b:ℝ)/a
      jointThreshold 2 (mixedVolume 2 d 1 t) h (1-z)
        (filtrationMean (mixedVolume 2 d) t) w D₀ < 0.0837) :
    ∃ E : PlaneCoverSampleMenu a b h w z D₀, LinearIndependent ℂ (fun i =>
      aeval (Sum.elim D.a D.b) (pairedBoundarySection D.θ 0 1^(E.columns i).1.val*filteredSectionMonomial (E.columns i))) := by
  classical
  obtain ⟨d,mixed,basis⟩ := branchFilteredJetMargin D 2 (by decide) full.1
  obtain ⟨m,T,subset,ind,_,_,margin⟩ := (basis a b ha hb h (1-z) w D₀ 0.0837
    (sub_lt_self _ zp) wp dp (budget d mixed)).exists
  have pos : 0 < T.card := by
    by_contra! bad
    have vac := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    subst T
    norm_num [monomialWeight] at margin
  let idx := (Fintype.equivFinOfCardEq (show Fintype.card ↥T=T.card by simp)).symm
  let e (i) := (idx i).val
  have sum : (∑ i,(e i).1.val : ℕ)=∑ t ∈ T,t.1.val := (Fintype.sum_equiv idx _ _ (fun _ => rfl)).trans
    (T.sum_coe_sort (fun t => t.1.val))
  let E : PlaneCoverSampleMenu a b h w z D₀ := ⟨m,T.card,pos,e,fun i => subset (idx i).property,by
    rw [sum,Nat.cast_sum]
    have time : 1-(1-z)=z := by ring
    norm_num [Nat.factorial,time] at margin ⊢
    rw [show 2*w^2*z=2*z*w^2 by ring,show 2*w+z=z+2*w by ring] at margin
    linarith only [margin]⟩
  exact ⟨E,ind.comp idx idx.injective⟩

/-- The strict budget for a fixed analytic row yields bounded section
degrees and a common starting scale before the branch and samples are chosen. -/
theorem planeDoubleCoverSampleSections {K : Type} [Field K] [NumberField K]
    (bound : ℕ) (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (C₀ H J : ℝ) (cp : 0 < C₀) (hp : 0 < H) (jp : 0 < J)
    (a b' leftDegree : ℕ) (ha : 0 < a) (hb : 0 < b') (h w z D₀ : ℝ)
    (wp : 0 < w) (zp : 0 < z) (z₁ : z ≤ 1) (row : planeCoverAnalyticRow leftDegree w z D₀)
    (budget : ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F), fullProjections D 2 →
      ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=2 → projectedDegree D.a 2 1 → PlaneSectionChart D leftDegree 2 →
      let t := (b':ℝ)/a
      jointThreshold 2 (mixedVolume 2 d 1 t) h (1-z)
        (filtrationMean (mixedVolume 2 d) t) w D₀ < 0.0837) :
    ∃ degree : ℕ, ∀ᶠ X : ℝ in atTop, ∀ η ρ : ℝ,
      (a:ℝ)*(η/5)+(b':ℝ)*((5-2*η)/5) ≤ a*h → 0.0837 ≤ ρ →
      ∀ (F : Type) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0 = 2 →
      projectedDegree D.a 2 1 → mixedVolume 2 d 1 1 ≤ bound → PlaneSectionChart D leftDegree 2 →
      ∃ m ≤ degree, pairedClassSampleSection T θ D 2 a b' m η η w ρ H J C₀ X l b := by
  let Menu := PlaneCoverSampleMenu a b' h w z D₀
  obtain ⟨menus,cover⟩ := planeDoubleCoverColumnFiniteCover bound
    (fun E : Menu => E.degree*a) (fun E => E.degree*b') PlaneCoverSampleMenu.count
    PlaneCoverSampleMenu.columns PlaneCoverSampleMenu.admissible
  have dp : 0 < D₀ := by
    rcases row with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> positivity
  have scales (E : Menu) := planeCoverFiniteSection.{0} E.positive T θ model l b C₀ H J cp hp jp
    a b' leftDegree h w z D₀ 0.0837 wp zp z₁ row E.columns E.admissible E.margin
  refine ⟨menus.sup PlaneCoverSampleMenu.degree,?_⟩
  filter_upwards [(eventually_all_finset menus).mpr (fun E _ => scales E),eventually_ge_atTop (1:ℝ)] with
    X cuts one η ρ height primes F _ _ D roots full d mixed left plane cap chart
  have strict (d' : ℕ → ℕ) (mixed' : MixedDegrees D 2 d') :=
    budget F D full d' mixed' ((surfaceMixedEqual D mixed' mixed).1.trans left) plane chart
  obtain ⟨E,ind⟩ := planeCoverSampleMenuExists D full a b' ha hb h w z D₀ wp zp dp strict
  obtain ⟨B,mem,rank⟩ := cover F D full d mixed left plane cap 1 1 ⟨E,(planeCoverSampleRank D E.columns).mp ind⟩
  refine ⟨B.degree,Finset.le_sup mem,?_⟩
  apply pairedClassSampleSectionMono T θ D 2 a b' B.degree η η η η w 0.0837 ρ H J C₀ X l b
    one hp.le jp.le le_rfl le_rfl primes
  exact cuts B mem η height F D roots chart ((planeCoverSampleRank D B.columns).mpr rank)

end
end SquareFreeQuintic
