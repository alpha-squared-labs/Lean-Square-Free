/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import Mathlib.Tactic

/-! Homogeneous sections in the normalized left coordinates of a split quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

/-- Restrict a section in the five normalized left coordinates to a split chart. -/
def quadricTangentAffineSection (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) : B →ₐ[ℂ] A :=
  aeval (fun j => C (c (ρ j))*quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ j))

private theorem tangentAffineSectionEval (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (q : Fin 2 → ℂ) (F : B) :
    aeval q (quadricTangentAffineSection ρ c E F)=
      aeval (quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint q))) F := by
  rw [quadricTangentAffineSection,comp_aeval_apply]
  apply congrArg (fun x : V => aeval x F)
  funext j
  rw [map_mul,aeval_C,Algebra.algebraMap_self_apply,quadricChartCoordinateValue]
  rfl

private theorem affineEvaluationDegree {ι : Type*} [Fintype ι] (x : ι → A)
    {F : MvPolynomial ι ℂ} {n : ℕ} (hom : F.IsHomogeneous n) (i : Fin 2)
    (bound : ∀ j, (x j).degreeOf i≤1) : (aeval x F).degreeOf i≤n := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
  intro m hm
  rw [aeval_monomial,MvPolynomial.algebraMap_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  calc
    _ ≤ ∑ j, m j := sum_le_sum (fun j _ => (degreeOf_pow_le ..).trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left (m j) (bound j)))
    _ = m.degree := (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)).symm
    _ = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hom (mem_support_iff.mp hm)

private theorem tangentAffineSectionDegree (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    {F : B} {n : ℕ} (hom : F.IsHomogeneous n) (i : Fin 2) :
    (quadricTangentAffineSection ρ c E F).degreeOf i≤n :=
  affineEvaluationDegree _ hom i (fun j =>
    (degreeOf_C_mul_le ..).trans (splitChartCoordinateDegree (quadricTangentCoordinateFrame ρ) c E (ρ j) i))

private theorem tangentAffineSectionZero (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    {F : B} {n : ℕ} (hom : F.IsHomogeneous n) (zero : quadricTangentAffineSection ρ c E F=0)
    (x : V) (sum : (∑ j,x j)=0) (form : quadricTangentNormalizedForm x=0) : aeval x F=0 := by
  let f := chartLeftSection ρ c E
  let G := aeval f F
  have grd : G.IsHomogeneous n := by
    simpa only [one_mul] using hom.aeval f (chartLeftSectionHom ρ c E)
  have vg : quadricSegreDehomogenize G=0 := by
    rw [show G=aeval f F from rfl,comp_aeval_apply,funext (chartLeftSectionAffine ρ c E)]
    exact zero
  let w := quadricTangentLeftVector ρ c x
  have norm := quadricTangentNormalizeLeftVector ρ c live x sum
  have det := model w
  rw [show quadricTangentNormalize ρ c w=x from norm,form,mul_zero] at det
  have ev := quadricSegreHomogeneousZero grd vg (E w) (sub_eq_zero.mp det)
  change aeval (E w) (aeval f F)=0 at ev
  rw [comp_aeval_apply,funext (fun j => chartLeftSectionValue ρ c E j (E w)),E.symm_apply_apply,norm] at ev
  exact ev

end
end SquareFreeQuintic
