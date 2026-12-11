/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic

/-! The part of a ruling determinant lost under a birational projection. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

private theorem noCommonRootAfterGcd (a b c : ℂ[X]) (hc : c ≠ 0)
    (g : ℂ[X]) (hg : g = gcd c (gcd a b))
    (a' b' c' : ℂ[X]) (ha' : a = g*a') (hb' : b = g*b') (hc' : c = g*c') :
    ∀ x : ℂ, c'.eval x = 0 → a'.eval x ≠ 0 ∨ b'.eval x ≠ 0 := by
  intro x cx
  by_contra! zero
  have lift (p p' : ℂ[X]) (eqn : p = g*p') (h : p'.eval x = 0) :
      g*(X-C x) ∣ p := by
    rw [eqn]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h)
  have dvd := dvd_gcd (lift c c' hc' cx)
    (dvd_gcd (lift a a' ha' zero.1) (lift b b' hb' zero.2))
  rw [←hg] at dvd
  have live := left_ne_zero_of_mul (hc' ▸ hc : g*c' ≠ 0)
  have bound := natDegree_le_of_dvd dvd live
  rw [natDegree_mul live (X_sub_C_ne_zero x),natDegree_X_sub_C] at bound
  omega

private theorem rulingCoprime {E : Type*} [Field E] [Algebra ℂ E]
    (v : E) (hv : Transcendental ℂ v) (a b c : ℂ[X]) (hc : c ≠ 0)
    (separate : ∀ x : ℂ,c.eval x = 0 → a.eval x ≠ 0 ∨ b.eval x ≠ 0) :
    IsCoprime (a.map (algebraMap ℂ E)*C v + b.map (algebraMap ℂ E)) (c.map (algebraMap ℂ E)) := by
  classical
  let f := algebraMap ℂ E
  let p := a.map f*C v + b.map f
  let q := c.map f
  let h := gcd p q
  have qnz : q ≠ 0 := map_ne_zero hc
  have hnz : h ≠ 0 := ne_zero_of_dvd_ne_zero qnz (gcd_dvd_right p q)
  apply (gcd_isUnit_iff p q).mp
  by_contra nu
  have deg : h.degree ≠ 0 := fun eqn => nu (isUnit_iff_degree_eq_zero.mpr eqn)
  have split : c.Splits := IsAlgClosed.splits _
  obtain ⟨r, hr⟩ := ((split.map f).of_dvd qnz (gcd_dvd_right p q)).exists_eval_eq_zero deg
  have vanishes {F : E[X]} (dvd : h ∣ F) : F.eval r = 0 := by
    obtain ⟨G, rfl⟩ := dvd
    rw [eval_mul,hr,zero_mul]
  obtain ⟨x, rfl⟩ := split.mem_range_of_isRoot hc (show q.IsRoot r from vanishes (gcd_dvd_right p q))
  have hx : c.eval x = 0 := f.injective (by simpa [q, eval_map_algebraMap] using vanishes (gcd_dvd_right p q))
  have relation : aeval v (C (a.eval x)*X+C (b.eval x) : ℂ[X]) = 0 := by
    simpa only [p,eval_add,eval_mul,eval_C,eval_map,eval₂_at_apply,aeval_def,eval₂_add,
      eval₂_mul,eval₂_C,eval₂_X,f] using vanishes (gcd_dvd_left p q)
  have clear := (transcendental_iff_injective.mp hv) (relation.trans (map_zero (aeval v)).symm)
  have ax := congrArg (fun F : ℂ[X] => F.coeff 1) clear
  have bx := congrArg (fun F : ℂ[X] => F.coeff 0) clear
  exact (separate x hx).elim (fun nz => nz (by simpa using ax)) (fun nz => nz (by simpa using bx))

private theorem rulingQuotientDegree {E : Type*} [Field E] {K : Type*} [Field K]
    [Algebra E K] (t w : K) (ht : Transcendental E t) (gen : E⟮w⟯ = ⊤)
    (p q : E[X]) (qnz : q ≠ 0) (coprime : IsCoprime p q)
    (eqn : w = aeval t p / aeval t q) : q.natDegree ≤ 1 := by
  let e := RatFunc.algEquivOfTranscendental t ht
  let v := algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q
  let f := E⟮t⟯.val.comp e.toAlgHom
  have fw : f v = w := by
    rw [eqn]
    change E⟮t⟯.val (e v) = _
    simp only [v,map_div₀,e,RatFunc.algEquivOfTranscendental_algebraMap]
    rw [←Polynomial.aeval_algHom_apply,←Polynomial.aeval_algHom_apply]
    rfl
  have into : E⟮w⟯ ≤ E⟮t⟯ := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (fw ▸ (e v).property))
  have full : E⟮t⟯ = ⊤ := top_unique (gen ▸ into)
  let F := e.trans ((IntermediateField.equivOfEq full).trans IntermediateField.topEquiv)
  have hw : F v = w := fw
  have vgen : E⟮v⟯ = ⊤ := by
    have eq := congrArg (fun J : IntermediateField E K => J.map F.symm.toAlgHom) gen
    simpa only [IntermediateField.adjoin_map,Set.image_singleton,AlgEquiv.coe_toAlgHom,←hw,
      AlgEquiv.symm_apply_apply,←AlgHom.fieldRange_eq_map,AlgEquiv.fieldRange_eq_top] using eq
  have degree := RatFunc.finrank_eq_max_natDegree v
  rw [vgen,IntermediateField.finrank_top] at degree
  have identity := (RatFunc.num_mul_eq_mul_denom_iff qnz).mpr (rfl : v = _)
  have dvd : q ∣ v.denom := coprime.symm.dvd_of_dvd_mul_left (identity ▸ dvd_mul_left q v.num)
  exact (natDegree_le_of_dvd dvd (RatFunc.denom_ne_zero v)).trans ((le_max_right _ _).trans degree.ge)

/-- When the two projected ratios generate the function field, the denominator
of the ruling parametrization loses at least two degrees to a common factor
of the three minors, counted with multiplicity. -/
theorem cubicProjectionCommonFactor {K : Type*} [Field K] [Algebra ℂ K]
    (t v w : K) (ht : Transcendental ℂ t) (hv : Transcendental ℂ v)
    (hw : Transcendental (ℂ⟮v⟯ : IntermediateField ℂ K) w)
    (gen : ℂ⟮v,w⟯ = ⊤) (a b c : ℂ[X]) (degree : c.natDegree = 3)
    (eqn : aeval t c*w = aeval t a*v + aeval t b) :
    ∃ g : ℂ[X],g ∣ a ∧ g ∣ b ∧ g ∣ c ∧ 2 ≤ g.natDegree := by
  let g := gcd c (gcd a b)
  have hc := ne_zero_of_natDegree_gt (show 0 < c.natDegree by omega)
  have gc : g ∣ c := gcd_dvd_left _ _
  have ga : g ∣ a := (gcd_dvd_right _ _).trans (gcd_dvd_left _ _)
  have gb : g ∣ b := (gcd_dvd_right _ _).trans (gcd_dvd_right _ _)
  refine ⟨g,ga,gb,gc,?_⟩
  obtain ⟨a',ha'⟩ := ga
  obtain ⟨b',hb'⟩ := gb
  obtain ⟨c',hc'⟩ := gc
  have gnz := left_ne_zero_of_mul (hc' ▸ hc : g*c' ≠ 0)
  have cnz := right_ne_zero_of_mul (hc' ▸ hc : g*c' ≠ 0)
  have atg := (transcendental_iff_injective.mp ht).ne (by simpa : g ≠ 0)
  have atc := (transcendental_iff_injective.mp ht).ne (by simpa : c' ≠ 0)
  let E := ℂ⟮v⟯
  let v' := AdjoinSimple.gen ℂ v
  let p := a'.map (algebraMap ℂ E)*C v' + b'.map (algebraMap ℂ E)
  let q := c'.map (algebraMap ℂ E)
  have qnz : q ≠ 0 := map_ne_zero cnz
  have equation : w = aeval t p / aeval t q := by
    have balance : aeval t c'*w = aeval t a'*v + aeval t b' := by
      apply mul_left_cancel₀ (show aeval t g ≠ 0 by simpa using atg)
      rw [mul_add,←mul_assoc,←mul_assoc,←map_mul,←map_mul,←map_mul,←hc',←ha',←hb']
      exact eqn
    have value : aeval t q = aeval t c' := by
      simp [q,aeval_map_algebraMap]
    rw [value]
    apply (eq_div_iff (show aeval t c' ≠ 0 by simpa using atc)).mpr
    rw [mul_comm w, balance]
    simp [p,aeval_map_algebraMap,show (v' : K)=v from rfl]
  have tr : Transcendental E t := by
    intro alg
    apply hw
    have mem : t ∈ algebraicClosure E K := mem_algebraicClosure_iff.mpr alg
    have ev (F : E[X]) : aeval t F ∈ algebraicClosure E K := by
      exact (Polynomial.aeval_algHom_apply (algebraicClosure E K).val ⟨t,mem⟩ F) ▸
        (aeval (⟨t,mem⟩ : algebraicClosure E K) F).property
    exact mem_algebraicClosure_iff.mp (equation ▸ (algebraicClosure E K).div_mem (ev p) (ev q))
  have wg : E⟮w⟯ = ⊤ := by
    have top : E⟮v,w⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℂ gen
    apply top_unique
    rw [←top]
    apply adjoin_le_iff.mpr
    exact Set.insert_subset (E⟮w⟯.algebraMap_mem v')
      (Set.singleton_subset_iff.mpr (subset_adjoin E _ (Set.mem_singleton _)))
  have vtr : Transcendental ℂ v' :=
    fun alg => hv ((isAlgebraic_algHom_iff E.val E.val.injective (a := v')).mpr alg)
  have coprime : IsCoprime p q := rulingCoprime v' vtr a' b' c' cnz (noCommonRootAfterGcd a b c hc g rfl a' b' c' ha' hb' hc')
  have lower := rulingQuotientDegree t w tr wg p q qnz coprime equation
  have degq : q.natDegree = c'.natDegree := natDegree_map _
  rw [hc',natDegree_mul gnz cnz] at degree
  omega

end
end SquareFreeQuintic
