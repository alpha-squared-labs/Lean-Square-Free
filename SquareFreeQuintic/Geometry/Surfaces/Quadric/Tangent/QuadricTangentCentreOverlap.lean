/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentCentreLengths
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicSum
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentCentreLengths
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicSum
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentLocalLengths
import Mathlib.Tactic

/-! Incidence and pairwise lengths of the coordinate conics at the five centres. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "U" => Polynomial ℂ

private theorem sharedParameter (i j : Fin 5) (ne : j≠i) (t : Option ℂ)
    (zero : quadricTangentProjectiveParameter i t j=0) :
    t=some (-1) ∨ t=some 0 ∨ t=some 1 := by
  have off : j+(3-i)≠3 := fun eq => ne (by
    have same := congrArg (fun x : Fin 5 => x+(i-3)) eq
    simpa only [show j+(3-i)+(i-3)=j by abel,show (3:Fin 5)+(i-3)=i by abel] using same)
  cases t with
  | none =>
    change quadricTangentConicBase (1:ℂ) ((0-1)*(1/2)) (j+(3-i))=0 at zero
    generalize j+(3-i)=k at zero off
    fin_cases k <;> norm_num [quadricTangentConicBase] at zero
    norm_num at off
  | some t =>
    change quadricTangentConicBase t ((1-t)*(1/2)) (j+(3-i))=0 at zero
    generalize j+(3-i)=k at zero off
    have fromV (z : (1-t)*(1/2)=0) : t=1 := by linear_combination -2*z
    have fromUV (z : t+(1-t)*(1/2)=0) : t= -1 := by linear_combination 2*z
    fin_cases k
    · have eq : ((1-t)*(1/2))^2=0 := neg_eq_zero.mp zero
      exact Or.inr (Or.inr (congrArg some (fromV ((pow_eq_zero_iff two_ne_zero).mp eq))))
    · have eq : (t+(1-t)*(1/2))^2=0 := zero
      exact Or.inl (congrArg some (fromUV ((pow_eq_zero_iff two_ne_zero).mp eq)))
    · rcases mul_eq_zero.mp zero with h | h
      · exact Or.inr (Or.inl (congrArg some (neg_eq_zero.mp h)))
      · exact Or.inl (congrArg some (fromUV h))
    · exact (off rfl).elim
    · rcases mul_eq_zero.mp zero with h | h
      · exact Or.inr (Or.inl (congrArg some (neg_eq_zero.mp h)))
      · exact Or.inr (Or.inr (congrArg some (fromV h)))

private theorem adjacentCoordinateRestriction (i : Fin 5) :
    quadricTangentConicRestriction i (X (i+1))=
      Polynomial.C (1/2:ℂ)*(Polynomial.X-Polynomial.C 0)*(Polynomial.X-Polynomial.C 1) := by
  apply Polynomial.funext
  intro t
  rw [quadricTangentConicRestrictionValue]
  simp only [aeval_X,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
  change quadricTangentConicBase t ((1-t)*(1/2)) (i+1+(3-i))=(1/2)*(t-0)*(t-1)
  rw [show i+1+(3-i)=(4:Fin 5) by fin_cases i <;> decide]
  change -t*((1-t)*(1/2))=_
  ring

private theorem adjacentCoordinateOrder (i : Fin 5) :
    let f := quadricTangentConicRestriction i (X (i+1))
    f≠0 ∧ f.rootMultiplicity 0=1 ∧ f.rootMultiplicity 1=1 := by
  intro f
  have eq : f=_ := adjacentCoordinateRestriction i
  let c : U := Polynomial.C (1/2:ℂ)
  let X₀ : U := Polynomial.X-Polynomial.C 0
  let X₁ : U := Polynomial.X-Polynomial.C 1
  have cn : c≠0 := Polynomial.C_ne_zero.mpr (by norm_num)
  have zn : X₀≠0 := Polynomial.X_sub_C_ne_zero _
  have on : X₁≠0 := Polynomial.X_sub_C_ne_zero _
  have fn : c*X₀*X₁≠0 := mul_ne_zero (mul_ne_zero cn zn) on
  change f=c*X₀*X₁ at eq
  rw [eq]
  refine ⟨fn,?_,?_⟩ <;>
    rw [Polynomial.rootMultiplicity_mul fn,Polynomial.rootMultiplicity_mul (mul_ne_zero cn zn)] <;>
    simp only [c,X₀,X₁,Polynomial.rootMultiplicity_C,zero_add,Polynomial.rootMultiplicity_X_sub_C] <;>
    norm_num

private theorem farCoordinateLive (i : Fin 5) :
    quadricTangentConicRestriction i (X (i+2))≠0 := by
  intro zero
  have atZero := quadricTangentConicRestrictionValue i (X (i+2)) 0
  rw [zero,Polynomial.eval_zero,aeval_X] at atZero
  change 0=quadricTangentConicBase (0:ℂ) ((1-0)*(1/2)) (i+2+(3-i)) at atZero
  rw [show i+2+(3-i)=0 by fin_cases i <;> decide] at atZero
  norm_num [quadricTangentConicBase] at atZero

variable (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))

local notation "a" => fun i => quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)
local notation "P" => quadricTangentCentrePoint ρ c E

include live dn model in
private theorem coordinateInParameter (i j : Fin 5) (t : ℂ)
    (pivot : quadricTangentConicSegre ρ c E false i t 3≠0)
    (nz : quadricTangentConicRestriction i (X j)≠0) :
    let z := quadricTangentConicSegre ρ c E false i t
    let p := ![z 1/z 3,z 2/z 3]
    planeAffinePointLength p (a i) (a j)=((quadricTangentConicRestriction i (X j)).rootMultiplicity t:ℕ∞) := by
  intro z p
  let L : A := C (c (ρ j))*a j
  have cap (k : Fin 2) : L.degreeOf k≤1 :=
    (degreeOf_C_mul_le _ _ _).trans (splitChartCoordinateDegree (quadricTangentCoordinateFrame ρ) c E (ρ j) k)
  have same (q : Fin 2 → ℂ) :
      aeval (quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint q))) (X j : B)=aeval q L := by
    rw [aeval_X,show L=C (c (ρ j))*a j from rfl,map_mul,aeval_C,Algebra.algebraMap_self_apply,
      quadricChartCoordinateValue]
    rfl
  have len := quadricTangentConicLocalLength ρ c live E d dn model false i t L
    (X j) (isHomogeneous_X ℂ j) cap same nz pivot
  change planeAffinePointLength p (a i) L=_ at len
  let Q := (vanishingIdeal ℂ {p} : Ideal A)
  let S := Localization.AtPrime Q
  let q := algebraMap A S
  have eq : Ideal.span ({q (a i),q L} : Set S)=Ideal.span {q (a i),q (a j)} := by
    change Ideal.span ({q (a i),q (C (c (ρ j))*a j)} : Set S)=_
    rw [map_mul]
    simpa only [mul_zero,zero_add] using
      pairIdealReplace (q (a i)) (q (a j)) (q (C (c (ρ j)))) 0 (((IsUnit.mk0 _ (live _)).map C).map q)
  unfold planeAffinePointLength planeLocalIntersection at len ⊢
  change Module.length S (S ⧸ Ideal.span {q (a i),q L})=_ at len
  rw [eq] at len
  exact len

include live dn model in
/-- Two different coordinate conics in the affine chart can meet only at
the occupied centres. The proof uses both parameter charts. -/
theorem quadricTangentCoordinatePairCentre (i j : Fin 5) (ne : i≠j) (p : Fin 2 → ℂ)
    (hi : eval p (a i)=0) (hj : eval p (a j)=0)
    (pivots : ∀ k, E (quadricTangentLeftVector ρ c (quadricTangentCentreVector k)) 3≠0) :
    p∈Set.range P := by
  obtain ⟨t,ht,eq⟩ := parameterAffineCovers ρ c live E d model dn i p hi
  have z := congrFun (parameterSegreAffine ρ c live E d model i t ht) j
  rw [eq] at z
  have eval := quadricChartCoordinateValue 1 (quadricTangentCoordinateFrame ρ) c E (ρ j) p
  change aeval p (a j)=cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c
    (E.symm (quadricAffineSegrePoint p)) (ρ j) at eval
  change quadricTangentProjectiveParameter i t j=quadricTangentProjectiveSegre ρ c E i t 3 *
    (c (ρ j)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c (E.symm (quadricAffineSegrePoint p)) (ρ j)) at z
  rw [←eval,aeval_eq_eval,hj,mul_zero,mul_zero] at z
  have ⟨left,mid,right⟩ := conicCentreParameters i
  rcases sharedParameter i j ne.symm t z with rfl|rfl|rfl
  · have h := projectiveCentrePoint ρ c E i (i+1) (-1) 1 one_ne_zero (pivots _) (by simpa using left)
    exact ⟨i+1,h.2.symm.trans eq⟩
  · have h := projectiveCentrePoint ρ c E i (i+2) 0 (-1/4) (by norm_num) (pivots _) mid
    exact ⟨i+2,h.2.symm.trans eq⟩
  · have h := projectiveCentrePoint ρ c E i (i+3) 1 1 one_ne_zero (pivots _) (by simpa using right)
    exact ⟨i+3,h.2.symm.trans eq⟩

include live dn model in
/-- At each occupied centre the two adjacent pairs have intersection
length one. The remaining pair has length at most two. -/
theorem quadricTangentCentreCrossLengths
    (pivots : ∀ k, E (quadricTangentLeftVector ρ c (quadricTangentCentreVector k)) 3≠0) (k : Fin 5) :
    planeAffinePointLength (P k) (a (k+2)) (a (k+3))=1 ∧
      planeAffinePointLength (P k) (a (k+3)) (a (k+4))=1 ∧
      planeAffinePointLength (P k) (a (k+2)) (a (k+4))≤2 := by
  let i := k+2
  let j := k+3
  have ij : i+1=j := by dsimp [i,j]; abel
  have j₁ : j+1=k+4 := by dsimp [j]; abel
  have both : i+2=k+4 := by dsimp [i]; abel
  have up : i+3=k := by dsimp [i]; fin_cases k <;> decide
  have mid : j+2=k := by dsimp [j]; fin_cases k <;> decide
  obtain ⟨zi,pi⟩ := projectiveCentrePoint ρ c E i k 1 1 one_ne_zero (pivots k)
    (by simpa only [up,one_smul] using (conicCentreParameters i).2.2)
  obtain ⟨zj,pj⟩ := projectiveCentrePoint ρ c E j k 0 (-1/4) (by norm_num) (pivots k)
    (by simpa only [mid] using (conicCentreParameters j).2.1)
  obtain ⟨ni,_,oi⟩ := adjacentCoordinateOrder i
  obtain ⟨nj,oj,_⟩ := adjacentCoordinateOrder j
  have first := coordinateInParameter ρ c live E d dn model i (i+1) 1 zi ni
  have second := coordinateInParameter ρ c live E d dn model j (j+1) 0 zj nj
  have far := coordinateInParameter ρ c live E d dn model i (i+2) 1 zi (farCoordinateLive i)
  dsimp only at first second far
  have degree : (quadricTangentConicRestriction i (X (i+2))).natDegree≤2 :=
    quadricTangentConicRestrictionDegree i (isHomogeneous_X ℂ (i+2))
  have cap : (quadricTangentConicRestriction i (X (i+2))).rootMultiplicity 1≤2 := by
    rw [←Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans degree)
  rw [pi,oi,ij] at first
  rw [pj,oj,j₁] at second
  rw [pi,both] at far
  refine ⟨by simpa using first,by simpa using second,?_⟩
  rw [far,←both]
  exact_mod_cast cap

end
end SquareFreeQuintic
