/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricOccupiedCentres
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricCentreCycle
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import Mathlib.Tactic

/-! A Segre chart whose two parameters are the conjugate tangent directions. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ

/-- In the cyclic numbering of the tangent centres, retain positions zero
through three and recover position four from the spanning equation. -/
def quadricTangentCoordinateFrame (ρ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  (Equiv.swap (3:Fin 5) 4).trans ρ

private theorem tangentFrameRetains (ρ : Equiv.Perm (Fin 5)) (i : Fin 4) :
    cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ) i=ρ i.castSucc := by
  have h : ∀ i : Fin 4, Equiv.swap (3:Fin 5) 4 ((3:Fin 5).succAbove i)=i.castSucc := by decide
  exact congrArg ρ (h i)

private def tangentPrefix {R : Type*} [Add R] (x : Fin 4 → R) : Fin 4 → R :=
  ![x 0,x 0+x 1,x 0+x 1+x 2,x 0+x 1+x 2+x 3]

private def tangentDifferences {R : Type*} [Sub R] (w : Fin 4 → R) : Fin 4 → R :=
  ![w 0,w 1-w 0,w 2-w 1,w 3-w 2]

private def tangentPrefixEquiv (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i,c i≠0) : W ≃ₗ[ℂ] W where
  toFun x := tangentPrefix (fun i => c (ρ i.castSucc)*x i)
  invFun w i := tangentDifferences w i/c (ρ i.castSucc)
  left_inv x := by
    funext i
    have telescope (v : W) : tangentDifferences (tangentPrefix v) i=v i := by
      fin_cases i <;> simp [tangentDifferences,tangentPrefix]
    dsimp only
    rw [telescope]
    exact mul_div_cancel_left₀ _ (live _)
  right_inv w := by
    have drop (i : Fin 4) : c (ρ i.castSucc)*(tangentDifferences w i/c (ρ i.castSucc))=
        tangentDifferences w i := mul_div_cancel₀ _ (live _)
    simp only [drop]
    funext i
    fin_cases i <;> simp [tangentPrefix,tangentDifferences]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [tangentPrefix,Pi.add_apply] <;> ring
  map_smul' s x := by
    funext i
    fin_cases i <;> simp [tangentPrefix,Pi.smul_apply,smul_eq_mul] <;> ring

private def tangentSegreValues {R : Type*} [CommRing R] (v α β : R) (w : Fin 4 → R) : Fin 4 → R :=
  ![v*(w 0+w 2-w 3),v*(w 3-α*w 2),w 3-β*w 2,w 1-w 2-w 3]

private def tangentSegreInverse (v α β : ℂ) (z : W) : W :=
  let x := (z 2-z 1/v)/(α-β)
  let y := z 2+β*x
  ![z 0/v-x+y,z 3+x+y,x,y]

private def tangentSegreEquiv (v α β : ℂ) (live : v≠0) (distinct : α≠β) : W ≃ₗ[ℂ] W where
  toFun := tangentSegreValues v α β
  invFun := tangentSegreInverse v α β
  left_inv x := by
    let z := tangentSegreValues v α β x
    have recov : (z 2-z 1/v)/(α-β)=x 2 := by
      change (x 3-β*x 2-v*(x 3-α*x 2)/v)/(α-β)=x 2
      rw [mul_div_cancel_left₀ _ live]
      apply (div_eq_iff (sub_ne_zero.mpr distinct)).mpr
      ring
    funext i
    change tangentSegreInverse v α β z i=x i
    unfold tangentSegreInverse
    rw [recov]
    fin_cases i <;>
      simp [z,tangentSegreValues,live,mul_div_cancel_left₀] <;> ring
  right_inv z := by
    let x := (z 2-z 1/v)/(α-β)
    have mulX : (α-β)*x=z 2-z 1/v := mul_div_cancel₀ _ (sub_ne_zero.mpr distinct)
    have middle : z 2+β*x-α*x=z 1/v := by linear_combination -mulX
    change tangentSegreValues v α β ![z 0/v-x+(z 2+β*x),z 3+x+(z 2+β*x),x,z 2+β*x]=z
    funext i
    fin_cases i
    · simp [tangentSegreValues,show z 0/v-x+(z 2+β*x)+x-(z 2+β*x)=z 0/v by ring,live,mul_div_cancel₀]
    · simp [tangentSegreValues,middle,live,mul_div_cancel₀]
    · simp [tangentSegreValues]
    · simp [tangentSegreValues]
      ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp [tangentSegreValues,Pi.add_apply] <;> ring
  map_smul' s x := by
    funext i
    fin_cases i <;> simp [tangentSegreValues,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem tangentPrefixesOfCentre (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i,c i≠0) (j : Fin 4) :
    tangentPrefixEquiv ρ c live
      (quadricLeftCentre c (ρ j.castSucc) (ρ (j.castSucc+1)) ∘
        cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)) = Pi.single j 1 := by
  have row (i : Fin 4) :
      c (ρ i.castSucc)*(quadricLeftCentre c (ρ j.castSucc) (ρ (j.castSucc+1)) ∘
        cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)) i =
        (if i.castSucc=j.castSucc then 1 else 0)-(if i.castSucc=j.castSucc+1 then 1 else 0) := by
    rw [Function.comp_apply,tangentFrameRetains,quadricLeftCentre,Pi.sub_apply,mul_sub]
    have single (a : Fin 5) :
        c (ρ i.castSucc)*(Pi.single (ρ a) (c (ρ a))⁻¹ : Fin 5 → ℂ) (ρ i.castSucc) =
          if i.castSucc=a then 1 else 0 := by
      by_cases eq : i.castSucc=a
      · simp [eq,live]
      · simp [ρ.injective.eq_iff,eq]
    rw [single,single]
  change tangentPrefix (fun i : Fin 4 => c (ρ i.castSucc)*_) = _
  simp_rw [row]
  funext i
  fin_cases i <;> fin_cases j <;> norm_num [tangentPrefix,Pi.single_apply]

set_option maxHeartbeats 1200000 in
private theorem tangentPolarCoordinates (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i,c i≠0) (Q : QuadraticForm ℂ W) (v : ℂ)
    (entry : ∀ i j : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))
      (quadricLeftCentre c (ρ j) (ρ (j+1)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)) =
      v*(quadricTangentGram i j:ℂ)) (z : W) :
    let w := tangentPrefixEquiv ρ c live z
    Q z = v*(w 0*(w 1-w 2-w 3)+w 1*w 2-w 1*w 3+w 2*w 3) := by
  intro w
  let T := tangentPrefixEquiv ρ c live
  let p (i : Fin 4) := quadricLeftCentre c (ρ i.castSucc) (ρ (i.castSucc+1)) ∘
    cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)
  have atP (i : Fin 4) : T (p i) = Pi.single i 1 := tangentPrefixesOfCentre ρ c live i
  have recover : (∑ i,w i • p i)=z := by
    apply T.injective
    rw [map_sum]
    simp only [map_smul,atP]
    let b := Pi.basisFun ℂ (Fin 4)
    have values (i : Fin 4) : b i = Pi.single i 1 := Pi.basisFun_apply _ _ i
    change (∑ i,w i • Pi.single i (1:ℂ))=w
    have coeff (i : Fin 4) : b.repr w i = w i := Pi.basisFun_repr _ _ _ _
    simpa only [coeff,values] using b.sum_repr w
  let B := Q.polarBilin
  have expansion : B z z = ∑ i : Fin 4,∑ j : Fin 4,(w i*w j)*(v*(quadricTangentGram i.castSucc j.castSucc:ℂ)) := by
    conv_lhs => rw [← recover]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have swap : B (p j) (p i)=B (p i) (p j) := by
      simp only [B,QuadraticMap.polarBilin_apply_apply]
      exact QuadraticMap.polar_comm Q _ _
    rw [swap,show B (p i) (p j)=_ from entry i.castSucc j.castSucc,mul_assoc]
  have diag : B z z=2*Q z := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
    two_smul,two_mul]
  rw [diag,Fin.sum_univ_four] at expansion
  norm_num [Fin.sum_univ_four,quadricTangentGram] at expansion
  linear_combination expansion/2

private theorem tangentSegreEquation (v δ : ℂ) (sq : δ^2=5) (w : W) :
    quadricChartForm 1 (tangentSegreValues v ((1+δ)/2) ((1-δ)/2) w) =
      v*(w 0*(w 1-w 2-w 3)+w 1*w 2-w 1*w 3+w 2*w 3) := by
  change v*(w 0+w 2-w 3)*(w 1-w 2-w 3) -
    v*(w 3-(1+δ)/2*w 2)*(w 3-(1-δ)/2*w 2) = _
  linear_combination (v * (w 2)^2 / 4) * sq

end
end SquareFreeQuintic
