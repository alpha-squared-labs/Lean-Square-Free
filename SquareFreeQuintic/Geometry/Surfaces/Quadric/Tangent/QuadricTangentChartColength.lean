/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentPairBudget
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentBaseColength
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentCentreLengths
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicSum
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicProjectiveDegree
import Mathlib.Tactic

/-! The length bound for the actual cofactor polynomials in a chart containing the pencil base. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

private theorem orderPosOnParameter (i : Fin 5) (F : B) {n : ℕ} (hom : F.IsHomogeneous n)
    (nz : quadricTangentConicRestriction i F≠0) (t : Option ℂ) :
    0<quadricTangentProjectiveOrder i F t ↔ aeval (quadricTangentProjectiveParameter i t) F=0 := by
  cases t with
  | none =>
    have live : quadricTangentConicReciprocalRestriction i F≠0 := by
      rw [conicReciprocalReflect i hom]
      exact Polynomial.reflect_eq_zero_iff.not.mpr nz
    change 0<(quadricTangentConicReciprocalRestriction i F).rootMultiplicity 0 ↔
      aeval (quadricTangentConicVector i 1 ((0-1)*(1/2:ℂ))) F=0
    rw [Polynomial.rootMultiplicity_pos live,Polynomial.IsRoot.def,reciprocalRestrictionValue]
  | some s =>
    change 0<(quadricTangentConicRestriction i F).rootMultiplicity s ↔
      aeval (quadricTangentConicAffine i (1/2:ℂ) s) F=0
    rw [Polynomial.rootMultiplicity_pos nz,Polynomial.IsRoot.def,quadricTangentConicRestrictionValue]

private theorem conicParameterNonzero (i : Fin 5) (t : Option ℂ) : quadricTangentProjectiveParameter i t≠0 := by
  cases t with
  | none =>
    have eq := (conicParameterRecover true i (1/2:ℂ) 0 (by norm_num)).1
    intro zero
    change quadricTangentConicParameter true i (1/2:ℂ) 0=0 at zero
    simp only [zero,Pi.zero_apply,conicParameterDen,ite_true,sub_zero] at eq
    exact zero_ne_one eq
  | some s =>
    have eq := (conicParameterRecover false i (1/2:ℂ) s (by norm_num)).1
    intro zero
    change quadricTangentConicParameter false i (1/2:ℂ) s=0 at zero
    simp only [zero,Pi.zero_apply,conicParameterDen,Bool.false_eq_true,ite_false,mul_zero,sub_zero] at eq
    exact zero_ne_one eq

/-- In normalized cyclic numbering the cofactor of the actual coordinate
uses the square of its hyperplane coefficient. -/
def quadricTangentAffineCofactor (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    {θ : V} (P₁ : QuadricTangentHomogeneousPencil θ 6) (i : Fin 5) : A :=
  (C (c (ρ i)))^2*quadricTangentAffineSection ρ c E (P₁.cofactor i)

private theorem tangentAffinePencilIdentity (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (θ : V) (P₁ : QuadricTangentHomogeneousPencil θ 6) (i : Fin 5) :
    let f := quadricTangentAffineSection ρ c E
    let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)
    f P₁.numerator-C (θ i)*f P₁.denominator=a^2*quadricTangentAffineCofactor ρ c E P₁ i := by
  intro f a
  let N := f P₁.numerator
  let L := f P₁.denominator
  have agree (p : Fin 2 → ℂ) (F : B) := (tangentAffineSectionEval ρ c E p F).symm
  apply MvPolynomial.funext
  intro p
  let z := quadricAffineSegrePoint p
  let w := E.symm z
  let x := quadricTangentNormalize ρ c w
  have eq := model w
  rw [show E w=z from E.apply_symm_apply z] at eq
  have zero : z 0*z 3-z 1*z 2=0 := by simp [z,quadricAffineSegrePoint]
  have shape : quadricTangentNormalizedForm x=0 := (mul_eq_zero.mp (eq.symm.trans zero)).resolve_left dn
  have h := P₁.rootIdentity x (quadricTangentNormalizeSum ρ c live w) shape i
  have coord := quadricChartCoordinateValue 1 (quadricTangentCoordinateFrame ρ) c E (ρ i) p
  have e : x i=c (ρ i)*aeval p a := by
    change aeval p a=cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ i) at coord
    change c (ρ i)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ i)=_
    rw [←coord]
  change aeval x P₁.numerator-θ i*aeval x P₁.denominator=(x i)^2*aeval x (P₁.cofactor i) at h
  rw [show aeval x P₁.numerator=aeval p N from agree p _,show aeval x P₁.denominator=aeval p L from agree p _,
    e,show aeval x (P₁.cofactor i)=aeval p (f (P₁.cofactor i)) from agree p _] at h
  have cofactor : aeval p (quadricTangentAffineCofactor ρ c E P₁ i)=
      (c (ρ i))^2*aeval p (f (P₁.cofactor i)) := by
    rw [quadricTangentAffineCofactor,map_mul,map_pow,aeval_C,Algebra.algebraMap_self_apply]
  simp only [←aeval_eq_eval,map_sub,map_mul,map_pow,aeval_C,Algebra.algebraMap_self_apply,cofactor]
  linear_combination h

set_option maxHeartbeats 1800000 in
/-- The degree-six time pencil and the five coordinate conics imply a
colength bound for every power of the cofactor ideal in a chart
containing the projective time base. -/
theorem quadricTangentCofactorChartColength (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (θ : V) (distinct : Function.Injective θ) (P₁ : QuadricTangentHomogeneousPencil θ 6)
    (rotation : ∀ (t : ℚ) (i j : Fin 5),
      (quadricTangentConicRestriction i P₁.denominator).rootMultiplicity (t:ℂ)=
        (quadricTangentConicRestriction j P₁.denominator).rootMultiplicity (t:ℂ))
    (inside : ∀ x : V, x≠0 → (∑ j,x j)=0 → quadricTangentNormalizedForm x=0 →
      aeval x P₁.numerator=0 → aeval x P₁.denominator=0 → E (quadricTangentLeftVector ρ c x) 3≠0) :
    let f := quadricTangentAffineSection ρ c E
    let b := quadricTangentAffineCofactor ρ c E P₁
    f P₁.numerator≠0 → f P₁.denominator≠0 → IsRelPrime (f P₁.numerator) (f P₁.denominator) →
    ∀ s : ℕ, let I := Ideal.span (Set.range b)
      Module.Finite ℂ (A ⧸ I^s) ∧ Module.finrank ℂ (A ⧸ I^s)≤12*(s+1).choose 2 := by
  classical
  intro f b nn ln prim s
  let a (i : Fin 5) := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)
  let N := f P₁.numerator
  let L := f P₁.denominator
  have agree (p : Fin 2 → ℂ) (F : B) := (tangentAffineSectionEval ρ c E p F).symm
  have degree (j : Fin 2) : N.degreeOf j≤6 ∧ L.degreeOf j≤6 :=
    ⟨tangentAffineSectionDegree ρ c E P₁.numeratorHom j,tangentAffineSectionDegree ρ c E P₁.denominatorHom j⟩
  have root (i : Fin 5) : N-C (θ i)*L=(a i)^2*b i :=
    tangentAffinePencilIdentity ρ c live E d dn model θ P₁ i
  have rootPivot (i : Fin 5) (t : Option ℂ) (ht : 0<quadricTangentProjectiveOrder i P₁.denominator t) :
      quadricTangentProjectiveSegre ρ c E i t 3≠0 := by
    let x := quadricTangentProjectiveParameter i t
    have on := parameterOn i t
    have l : aeval x P₁.denominator=0 :=
      (orderPosOnParameter i _ P₁.denominatorHom (P₁.restrictionLive i) t).mp ht
    have n := P₁.rootIdentity x on.1 on.2.1 i
    rw [l,show x i=0 from on.2.2,mul_zero,sub_zero,zero_pow two_ne_zero,zero_mul] at n
    exact inside x (conicParameterNonzero i t) on.1 on.2.1 n l
  have conics (i : Fin 5) := quadricTangentConicAffineLengthSum ρ c live E d model dn i L P₁.denominator
    P₁.denominatorHom (fun j => (degree j).2) (fun q => agree q _) (P₁.restrictionLive i) (rootPivot i)
  have pivots (k : Fin 5) : E (quadricTangentLeftVector ρ c (quadricTangentCentreVector k)) 3≠0 := by
    let i := k+3
    have mid : i+2=k := by dsimp only [i]; fin_cases k <;> decide
    have h := rootPivot i (some 0)
      (by exact Nat.zero_lt_two.trans_le (conicCentreRootBounds distinct P₁ i).2.1)
    change E (quadricTangentLeftVector ρ c (quadricTangentConicParameter false i (1/2:ℂ) 0)) 3≠0 at h
    rw [(conicCentreParameters i).2.1,mid,map_smul,map_smul] at h
    exact fun zero => h (by simp [Pi.smul_apply,zero])
  obtain ⟨extra,budget,choice⟩ := quadricTangentCentrePairBudget ρ c live E d dn model L pivots (fun k => by
    let g (i : Fin 5) := quadricTangentConicRestriction i P₁.denominator
    let i := k+2
    let j := k+3
    let l := k+4
    have ends : i+3=k := by dsimp only [i]; fin_cases k <;> decide
    have mid : j+2=k := by dsimp only [j]; fin_cases k <;> decide
    have start : l+1=k := by dsimp only [l]; fin_cases k <;> decide
    have exactLen (w : Fin 5) (t u : ℂ) (un : u≠0)
        (p : quadricTangentConicParameter false w (1/2:ℂ) t=u • quadricTangentCentreVector k) :
        planeAffinePointLength (quadricTangentCentrePoint ρ c E k) (a w) L=( (g w).rootMultiplicity t:ℕ∞) := by
      obtain ⟨z,coords⟩ := projectiveCentrePoint ρ c E w k t u un (pivots k) p
      have len := quadricTangentConicLocalLength ρ c live E d dn model false w t L P₁.denominator
        P₁.denominatorHom (fun r => (degree r).2) (fun q => agree q _) (P₁.restrictionLive w) z
      rw [coords] at len
      exact len
    have lenU := exactLen i 1 1 one_ne_zero (by simpa only [ends,one_smul] using (conicCentreParameters i).2.2)
    have lenV := exactLen j 0 (-1/4) (by norm_num) (by simpa only [mid] using (conicCentreParameters j).2.1)
    have lenW := exactLen l (-1) 1 one_ne_zero (by simpa only [start,one_smul] using (conicCentreParameters l).1)
    have pos : (g i).rootMultiplicity 1=(g 0).rootMultiplicity 1 := by simpa using rotation 1 i 0
    have zero : (g j).rootMultiplicity 0=(g 0).rootMultiplicity 0 := by simpa using rotation 0 j 0
    have neg : (g l).rootMultiplicity (-1)=(g 0).rootMultiplicity (-1) := by simpa using rotation (-1) l 0
    obtain ⟨lo,me,hi,total⟩ := conicCentreRootBounds distinct P₁ 0
    refine ⟨(g i).rootMultiplicity 1,(g j).rootMultiplicity 0,(g l).rootMultiplicity (-1),lenU,lenV,lenW,?_,?_,?_,?_⟩
    · exact pos.symm ▸ hi
    · exact zero.symm ▸ me
    · exact neg.symm ▸ lo
    · rw [pos,zero,neg]
      change (g 0).rootMultiplicity (-1)+(g 0).rootMultiplicity 0+(g 0).rootMultiplicity 1≤12 at total
      omega)
  exact quadricTangentCofactorColength N L a b θ distinct nn ln prim degree root
    (fun i => by
      obtain ⟨T,support,length⟩ := conics i
      refine ⟨T,fun p hp => (support p).mp hp,?_⟩
      change 12≤∑ p ∈ T,planeAffinePointLength p
        (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)) L
      rw [length]
      norm_num)
    extra (fun T _ => budget T) (fun p _ _ => choice p) s

end
end SquareFreeQuintic
