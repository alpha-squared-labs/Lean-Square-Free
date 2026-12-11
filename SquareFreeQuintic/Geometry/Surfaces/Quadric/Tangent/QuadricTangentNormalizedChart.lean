/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConic
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentParameters
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import Mathlib.Tactic

/-! Comparing the normalized quadric to the actual affine chart. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

/-- The normalized cyclic coordinates of a left vector in the retained frame. -/
def quadricTangentNormalize (ρ : Equiv.Perm (Fin 5)) (c : V) (w : W) : V :=
  fun i => c (ρ i)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ i)

/-- Undo the scaling of the four retained coordinates. -/
def quadricTangentLeftVector (ρ : Equiv.Perm (Fin 5)) (c : V) : V →ₗ[ℂ] W where
  toFun x i := x i.castSucc / c (ρ i.castSucc)
  map_add' x y := by funext j; exact add_div (x j.castSucc) _ _
  map_smul' a x := by funext j; exact mul_div_assoc a (x j.castSucc) _

theorem quadricTangentNormalizeSum (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0) (w : W) :
    (∑ i,quadricTangentNormalize ρ c w i)=0 := by
  let e := quadricTangentCoordinateFrame ρ
  have s := Equiv.sum_comp ρ (fun i => c i*cubicCommonSpaceLift e c w i)
  exact s.trans (by simpa only [Algebra.algebraMap_self_apply] using cubicCommonSpaceLiftRelation e c (live (e 3)) w)

theorem quadricTangentLeftVectorNormalize (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0) (w : W) :
    quadricTangentLeftVector ρ c (quadricTangentNormalize ρ c w)=w := by
  funext j
  have p := congrFun (cubicCommonSpaceLiftProjection (quadricTangentCoordinateFrame ρ) c w) j
  have hp : cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ j.castSucc)=w j := by
    simpa only [Function.comp_apply,tangentFrameRetains] using p
  change (c (ρ j.castSucc)*_)/c (ρ j.castSucc)=w j
  rw [hp,mul_div_cancel_left₀ _ (live _)]

theorem quadricTangentNormalizeLeftVector (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (x : V) (sum : (∑ i,x i)=0) :
    quadricTangentNormalize ρ c (quadricTangentLeftVector ρ c x)=x := by
  let e := quadricTangentCoordinateFrame ρ
  let y : V := fun i => x (ρ.symm i)/c i
  have unscale (j : Fin 5) : c (ρ j)*y (ρ j)=x j := by
    simpa only [y,Equiv.symm_apply_apply] using (mul_div_cancel₀ (x j) (live (ρ j)))
  have rel : (∑ i,c i*y i)=0 := by
    rw [← Equiv.sum_comp ρ (fun i => c i*y i)]
    simpa only [Function.comp_apply,unscale] using sum
  have retained : quadricTangentLeftVector ρ c x=y ∘ cubicCommonPlaneCoordinates e := by
    funext j
    change x j.castSucc / c (ρ j.castSucc) = y (cubicCommonPlaneCoordinates e j)
    rw [tangentFrameRetains ρ]
    simp [y]
  have lifted := cubicCommonSpaceLiftReconstruct e c (live _) y
    (by simpa only [Algebra.algebraMap_self_apply] using rel)
  funext j
  change c (ρ j)*cubicCommonSpaceLift e c (quadricTangentLeftVector ρ c x) (ρ j)=x j
  rw [retained,lifted,unscale]

private theorem tangentNormalizedRows (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (η r δ : ℂ) (coords : quadricTangentChartCoordinates ρ c E η r δ) (w : W) :
    let x := quadricTangentNormalize ρ c w
    let α := (1+δ)/2
    let β := (1-δ)/2
    E w 0=η*r*(x 4-x 2) ∧ E w 1=η*(β*x 3-α/2*(x 2+x 4)) ∧
    E w 2=η*(α*x 3-β/2*(x 2+x 4)) ∧ E w 3=η*r⁻¹*(x 0+x 3/2+3*x 4/4+x 2/4) := by
  intro x α β
  have r1 := (coords w).2.1 (1:Fin 2)
  have r2 := (coords w).2.1 (0:Fin 2)
  change 2*E w 1=η*(2*β*x 3-α*(x 2+x 4)) at r1
  change 2*E w 2=η*(2*α*x 3-β*(x 2+x 4)) at r2
  exact ⟨(coords w).1,by linear_combination r1/2,by linear_combination r2/2,(coords w).2.2⟩

set_option maxHeartbeats 1200000 in
/-- In the retained frame the Segre determinant is a nonzero multiple of
the cyclic quadratic form. -/
theorem quadricTangentNormalizedDeterminant (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (rn : r≠0) (sq : δ^2=5)
    (coords : quadricTangentChartCoordinates ρ c E η r δ) (w : W) :
    E w 0*E w 3-E w 1*E w 2=η^2/2*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w) := by
  let x := quadricTangentNormalize ρ c w
  have sum : (∑ j,x j)=0 := quadricTangentNormalizeSum ρ c live w
  have ⟨h0,h1,h2,h3⟩ := tangentNormalizedRows ρ c E η r δ coords w
  change E w 0*E w 3-E w 1*E w 2=η^2/2*quadricTangentNormalizedForm x
  have p : E w 0*E w 3=η^2*(x 4-x 2)*(x 0+x 3/2+3*x 4/4+x 2/4) := by
    rw [h0,h3]
    change η*r*(x 4-x 2)*(η*r⁻¹*(x 0+x 3/2+3*x 4/4+x 2/4))=_
    field_simp [rn]
  rw [Fin.sum_univ_five] at sum
  have x1 : x 1= -x 0-x 2-x 3-x 4 := by linear_combination sum
  unfold quadricTangentNormalizedForm
  simp only [p,h1,h2,Fin.sum_univ_five,show (0:Fin 5)+1=1 by decide,show (1:Fin 5)+1=2 by decide,
    show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide,show (4:Fin 5)+1=0 by decide,x1]
  change η^2*(x 4-x 2)*(x 0+x 3/2+3*x 4/4+x 2/4)-
    η*((1-δ)/2*x 3-(1+δ)/2/2*(x 2+x 4))*(η*((1+δ)/2*x 3-(1-δ)/2/2*(x 2+x 4)))=_
  linear_combination (η^2*(2*x 3+x 2+x 4)^2/16)*sq

private theorem tangentNormalizedThird (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (η r δ : ℂ) (coords : quadricTangentChartCoordinates ρ c E η r δ) (y : W) :
    let x := quadricTangentNormalize ρ c (E.symm y)
    let α := (1+δ)/2
    let β := (1-δ)/2
    η*δ*x 3=α*y 2-β*y 1 ∧ η*δ*(x 2+x 4)=2*(β*y 2-α*y 1) := by
  intro x α β
  have ⟨_,first,second,_⟩ := tangentNormalizedRows ρ c E η r δ coords (E.symm y)
  rw [E.apply_symm_apply] at first second
  change y 1=η*(β*x 3-α/2*(x 2+x 4)) at first
  change y 2=η*(α*x 3-β/2*(x 2+x 4)) at second
  rw [first,second]
  dsimp only [α,β]
  constructor <;> ring

private theorem tangentNormalizedAtCorner (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0) (dn : δ≠0)
    (coords : quadricTangentChartCoordinates ρ c E η r δ) :
    let y := (Pi.basisFun ℂ (Fin 4)) 0
    let x := quadricTangentNormalize ρ c (E.symm y)
    x 3=0 ∧ ∀ j, j≠3 → x j≠0 := by
  intro y x
  have atY (j : Fin 4) : y j=(if j=0 then 1 else 0) := by simp [y,Pi.basisFun_apply,Pi.single_apply]
  have ⟨first,_,_,last⟩ := tangentNormalizedRows ρ c E η r δ coords (E.symm y)
  rw [E.apply_symm_apply,atY,ite_eq_left rfl] at first
  rw [E.apply_symm_apply,atY,ite_eq_right (by decide : (3:Fin 4)≠0)] at last
  change 1=η*r*(x 4-x 2) at first
  change 0=η*r⁻¹*(x 0+x 3/2+3*x 4/4+x 2/4) at last
  have delta : η*δ≠0 := mul_ne_zero ηn dn
  have ⟨t,q⟩ := tangentNormalizedThird ρ c E η r δ coords y
  simp only [atY,show (2:Fin 4)≠0 by decide,show (1:Fin 4)≠0 by decide,ite_false,mul_zero,sub_zero] at t q
  have t0 : x 3=0 := (mul_eq_zero.mp t).resolve_left delta
  have q0 : x 2+x 4=0 := (mul_eq_zero.mp q).resolve_left delta
  have diff : x 4-x 2≠0 := by intro z; rw [z,mul_zero] at first; exact one_ne_zero first
  have x4 : x 4≠0 := by
    intro z
    rw [z,add_zero] at q0
    exact diff (by rw [z,q0,sub_zero])
  have x2 : x 2≠0 := by
    intro z
    rw [z,zero_add] at q0
    exact x4 q0
  have l : x 0+x 3/2+3*x 4/4+x 2/4=0 := (mul_eq_zero.mp last.symm).resolve_left (mul_ne_zero ηn (inv_ne_zero rn))
  have x0 : x 0≠0 := by
    intro z
    rw [z,t0] at l
    exact x4 (by linear_combination 2*l-q0/2)
  have s : (∑ j,x j)=0 := quadricTangentNormalizeSum ρ c live _
  rw [Fin.sum_univ_five,t0] at s
  have x1 : x 1≠0 := by intro z; rw [z] at s; exact x0 (by linear_combination s-q0)
  refine ⟨t0,fun j hj => ?_⟩
  fin_cases j
  · exact x0
  · exact x1
  · exact x2
  · exact (hj rfl).elim
  · exact x4

private theorem tangentBilinearAxis (w : W) (j : Fin 2)
    (live : w 0≠0 ∨ w (Fin.castSucc j).succ≠0) :
    (C (w 0)*(X 0*X 1)+C (w 1)*X 0+C (w 2)*X 1+C (w 3):A).degreeOf j=1 := by
  let P : A := C (w 0)*(X 0*X 1)+C (w 1)*X 0+C (w 2)*X 1+C (w 3)
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 1+Finsupp.single 1 1
  have mAll (k : Fin 2) : m k=1 := by fin_cases k <;> simp [m]
  have xy : (X 0*X 1:A)=monomial m 1 := by
    change monomial (Finsupp.single 0 1) (1:ℂ)*monomial (Finsupp.single 1 1) 1=monomial m 1
    rw [monomial_mul_monomial,mul_one]
  have off (k : Fin 2) : m≠Finsupp.single k 1 := by
    intro eq
    have c := congrFun (congrArg (fun d : Fin 2 →₀ ℕ => (d : Fin 2 → ℕ)) eq) (k+1)
    have ne : ∀ i : Fin 2, i+1≠i := by decide
    simp [mAll,ne k] at c
  have mz : m≠0 := by intro eq; have h := mAll 0; rw [eq,Finsupp.zero_apply] at h; omega
  have apart : Finsupp.single (0:Fin 2) (1:ℕ)≠Finsupp.single 1 1 := by
    intro eq
    have atZero := congrArg (fun d : Fin 2 →₀ ℕ => d 0) eq
    simp at atZero
  have nz (k : Fin 2) : Finsupp.single k (1:ℕ)≠0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have cm : P.coeff m=w 0 := by
    simp [P,xy,coeff_X,mz.symm,(off 0).symm,(off 1).symm]
  have c0 : P.coeff (Finsupp.single 0 1)=w 1 := by
    simp [P,xy,coeff_X,off 0,apart.symm,(nz 0).symm]
  have c1 : P.coeff (Finsupp.single 1 1)=w 2 := by
    simp [P,xy,coeff_X,off 1,apart,(nz 1).symm]
  apply le_antisymm (segreAxisDegree w j)
  rcases live with top | side
  · have bound := le_degreeOf_of_mem_support j (mem_support_iff.mpr (cm.symm ▸ top))
    simpa only [mAll] using bound
  · fin_cases j
    · have h := le_degreeOf_of_mem_support 0 (mem_support_iff.mpr (c0.symm ▸ side))
      simpa using h
    · have h := le_degreeOf_of_mem_support 1 (mem_support_iff.mpr (c1.symm ▸ side))
      simpa using h

set_option maxHeartbeats 1250000 in
/-- No original coordinate section loses degree when dehomogenized in
the reciprocal Segre chart. Both separate degrees are exactly one. -/
theorem quadricTangentCoordinateAxisDegree (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0) (sq : δ^2=5)
    (coords : quadricTangentChartCoordinates ρ c E η r δ) (i : Fin 5) (j : Fin 2) :
    (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E i).degreeOf j=1 := by
  let w (l : Fin 4) := cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i
  have dn : δ≠0 := by intro h; rw [h] at sq; norm_num at sq
  have minus : (1-δ)/2≠0 := by
    intro h
    have d : δ=1 := by linear_combination -2*h
    rw [d] at sq
    norm_num at sq
  have plus : (1+δ)/2≠0 := by
    intro h
    have d : δ= -1 := by linear_combination 2*h
    rw [d] at sq
    norm_num at sq
  rw [coordinateExpression]
  apply tangentBilinearAxis w j
  let k := ρ.symm i
  have ki : ρ k=i := ρ.apply_symm_apply i
  have normalized (l : Fin 4) : quadricTangentNormalize ρ c (E.symm (Pi.basisFun ℂ (Fin 4) l)) k=c i*w l := by
    simp only [quadricTangentNormalize,ki,w]
  by_cases h : k=3
  · right
    let l := (Fin.castSucc j).succ
    let y := Pi.basisFun ℂ (Fin 4) l
    have atY (a : Fin 4) : y a=if a=l then 1 else 0 := by simp [y,Pi.basisFun_apply,Pi.single_apply]
    have t := (tangentNormalizedThird ρ c E η r δ coords y).1
    change η*δ*quadricTangentNormalize ρ c (E.symm y) 3=((1+δ)/2)*y 2-((1-δ)/2)*y 1 at t
    rw [← h,normalized l,atY,atY] at t
    intro z
    rw [show w l=0 from z,mul_zero,mul_zero] at t
    fin_cases j
    · change 0=((1+δ)/2)*0-((1-δ)/2)*1 at t
      exact minus (by linear_combination t)
    · change 0=((1+δ)/2)*1-((1-δ)/2)*0 at t
      exact plus (by linear_combination -t)
  · left
    have nz := (tangentNormalizedAtCorner ρ c live E η r δ ηn rn dn coords).2 k h
    rw [normalized] at nz
    exact (mul_ne_zero_iff.mp nz).2

end
end SquareFreeQuintic
