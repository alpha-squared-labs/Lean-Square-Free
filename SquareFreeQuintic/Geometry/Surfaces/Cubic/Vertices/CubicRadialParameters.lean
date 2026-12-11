/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Analysis.Complex.Basic
import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.Tactic

/-! Coordinates for the affine blowup chart at a smooth surface point. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IntermediateField TauCeti
noncomputable section

/-- The two coordinates after substituting a transverse parameter and an
indeterminate slope in the affine chart of the point blowup. -/
def cubicRadialParameters (w : Fin 2 → ℂ) : Fin 2 → (RatFunc ℂ)[X] :=
  ![C (algebraMap ℂ (RatFunc ℂ) (w 0))+X,
    C (algebraMap ℂ (RatFunc ℂ) (w 1))+C RatFunc.X*X]

private theorem radialGenerate (w : Fin 2 → ℂ) :
    let E := RatFunc ℂ
    let F := RatFunc E
    let t := fun i : Fin 2 => algebraMap E[X] F (cubicRadialParameters w i)
    IntermediateField.adjoin ℂ (Set.range t)=⊤ := by
  intro E F t
  let : Field F := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  let S := IntermediateField.adjoin ℂ (Set.range t)
  let g := IsScalarTower.toAlgHom ℂ E F
  let T : F := RatFunc.X
  have first : t 0=algebraMap ℂ F (w 0)+T := by
    simp only [t,cubicRadialParameters,Matrix.cons_val_zero,map_add]
    rfl
  have second : t 1=algebraMap ℂ F (w 1)+g (RatFunc.X : E)*T := by
    simp only [t,cubicRadialParameters,Matrix.cons_val_one,Matrix.cons_val_zero,map_add,map_mul]
    rfl
  have tm (i : Fin 2) : t i∈S := subset_adjoin ℂ _ ⟨i,rfl⟩
  have variable_mem : T∈S := by
    have val : T=t 0-algebraMap ℂ F (w 0) := by rw [first,add_sub_cancel_left]
    exact val ▸ S.sub_mem (tm 0) (S.algebraMap_mem _)
  have slope_mem : g (RatFunc.X : E)∈S := by
    have val : g (RatFunc.X : E)=(t 1-algebraMap ℂ F (w 1))/T := by
      have tn : T≠0 := RatFunc.X_ne_zero
      apply (eq_div_iff tn).mpr
      rw [second,add_sub_cancel_left]
    exact val ▸ S.div_mem (S.sub_mem (tm 1) (S.algebraMap_mem _)) variable_mem
  have coeff_mem (r : E) : g r∈S := by
    have h : IntermediateField.adjoin ℂ ({RatFunc.X} : Set E) ≤ S.comap g := by
      rw [adjoin_le_iff,Set.singleton_subset_iff]
      exact slope_mem
    rw [RatFunc.adjoin_X] at h
    exact h (show r∈(⊤ : IntermediateField ℂ E) from trivial)
  let U : IntermediateField E F := S.toSubfield.toIntermediateField coeff_mem
  have h : IntermediateField.adjoin E ({T} : Set F) ≤ U := by
    rw [adjoin_le_iff,Set.singleton_subset_iff]
    exact variable_mem
  rw [RatFunc.adjoin_X] at h
  exact top_unique fun r hr => h (show r∈(⊤ : IntermediateField E F) from trivial)

private def chartEquiv {K : Type} [Field K] [Algebra ℂ K] {t : Fin 2 → K}
    (ind : AlgebraicIndependent ℂ t) (gen : IntermediateField.adjoin ℂ (Set.range t)=⊤) :
    FractionRing (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] K :=
  ind.aevalEquivField.trans ((IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv)

private theorem chartEquiv_variable {K : Type} [Field K] [Algebra ℂ K] {t : Fin 2 → K}
    (ind : AlgebraicIndependent ℂ t) (gen : IntermediateField.adjoin ℂ (Set.range t)=⊤) (i : Fin 2) :
    chartEquiv ind gen (algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X i))=t i := by
  change ((ind.aevalEquivField (algebraMap (MvPolynomial (Fin 2) ℂ) _ (MvPolynomial.X i))) : K)=t i
  rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]

/-- The radial substitution induces a complex field isomorphism. In
particular, it can be applied to the actual branch's input and cofactor
functions, with their original incidence identities preserved. -/
theorem cubicRadialChartEquiv {K : Type} [Field K] [Algebra ℂ K] (t : Fin 2 → K)
    (ind : AlgebraicIndependent ℂ t) (gen : IntermediateField.adjoin ℂ (Set.range t)=⊤)
    (w : Fin 2 → ℂ) :
    ∃ f : K ≃ₐ[ℂ] RatFunc (RatFunc ℂ), ∀ i : Fin 2,
      f (t i)=algebraMap _ _ (cubicRadialParameters w i) := by
  let E := RatFunc ℂ
  let F := RatFunc E
  let : Field F := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  let v := fun i : Fin 2 => algebraMap E[X] F (cubicRadialParameters w i)
  have top : IntermediateField.adjoin ℂ (Set.range v)=⊤ := radialGenerate w
  have dim : Algebra.trdeg ℂ F=2 := by
    rw [← trdeg_add_eq ℂ E,(IsFunctionField.ratFunc ℂ).trdeg_eq_one,
      (IsFunctionField.ratFunc E).trdeg_eq_one]
    norm_num
  have alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range v)) F := by
    rw [top]
    infer_instance
  have indV : AlgebraicIndependent ℂ v :=
    ((IntermediateField.isAlgebraic_adjoin_iff_top.mp alg).isTranscendenceBasis_of_lift_le_trdeg_of_finite
      ℂ v (by simp [dim])).1
  refine ⟨(chartEquiv ind gen).symm.trans (chartEquiv indV top),fun i => ?_⟩
  change chartEquiv indV top ((chartEquiv ind gen).symm (t i))=v i
  rw [←chartEquiv_variable ind gen i,AlgEquiv.symm_apply_apply,chartEquiv_variable]

end
end SquareFreeQuintic
