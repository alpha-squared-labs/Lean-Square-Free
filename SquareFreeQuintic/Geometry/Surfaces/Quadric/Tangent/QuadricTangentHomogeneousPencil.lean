/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentNormalizedChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import Mathlib.Tactic

/-! One homogeneous time pencil shared by all five coordinate conics. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

/-- A single pencil and its five reduced cofactors in the cyclic left
coordinates. The degree refers to homogeneous Segre sections. -/
structure QuadricTangentHomogeneousPencil (θ : V) (k : ℕ) where
  numerator : B
  denominator : B
  cofactor : Fin 5 → B
  numeratorHom : numerator.IsHomogeneous k
  denominatorHom : denominator.IsHomogeneous k
  cofactorHom : ∀ j,(cofactor j).IsHomogeneous (k-2)
  rootIdentity : ∀ x : V, (∑ j,x j)=0 → quadricTangentNormalizedForm x=0 → ∀ j,
    aeval x numerator-θ j*aeval x denominator=(x j)^2*aeval x (cofactor j)
  restrictionLive : ∀ j,quadricTangentConicRestriction j denominator≠0

private def segreSectionPull (T : V →ₗ[ℂ] W) : P →ₐ[ℂ] B :=
  aeval (fun i => fibreCentreLinearEquation (fun j => T ((Pi.basisFun ℂ (Fin 5)) j) i))

private theorem segreSectionPullHom (T : V →ₗ[ℂ] W) {P₀ : P} {k : ℕ} (h : P₀.IsHomogeneous k) :
    (segreSectionPull T P₀).IsHomogeneous k := by
  simpa only [segreSectionPull,one_mul] using h.aeval _ (fun _ => fibreCentreLinearEquationHom _)

private theorem segreSectionPullEval (T : V →ₗ[ℂ] W) (G : P) (x : V) :
    aeval x (segreSectionPull T G)=aeval (T x) G := by
  rw [segreSectionPull,comp_aeval_apply]
  apply congrArg (fun y : W => aeval y G)
  funext i
  let b := Pi.basisFun ℂ (Fin 5)
  have eq := congrArg (fun y : V => T y i) (b.sum_repr x)
  simpa only [b,Pi.basisFun_repr,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    fibreCentreLinearEquation,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,mul_comm] using eq

set_option maxHeartbeats 1850000 in
/-- The actual affine pencil lifts to one homogeneous pencil, and its
denominator is nonzero on every coordinate conic. -/
theorem quadricTangentLiftPencil (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0) (sq : δ^2=5)
    (coordinates : quadricTangentChartCoordinates ρ c E η r δ)
    (θ : V) (N L : A) (prim : IsRelPrime N L) (k : ℕ) (order : 2≤k)
    (axis : ∀ j, max (N.degreeOf j) (L.degreeOf j) ≤ k)
    (roots : ∀ j, (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ j))^2∣N-C (θ j)*L) :
    ∃ P₁ : QuadricTangentHomogeneousPencil θ k, ∀ p : Fin 2 → ℂ,
      let x := quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint p))
      aeval x P₁.numerator=aeval p N ∧ aeval x P₁.denominator=aeval p L := by
  let e := quadricTangentCoordinateFrame ρ
  let a (i : Fin 5) := C (c (ρ i))*quadricChartCoordinate 1 e c E (ρ i)
  have au (i) : IsUnit (C (c (ρ i)) : A) := (IsUnit.mk0 _ (live _)).map C
  have nonzeroCoord (i : Fin 5) : quadricChartCoordinate 1 e c E (ρ i)≠0 := by
    intro zero
    have deg := quadricTangentCoordinateAxisDegree ρ c live E η r δ ηn rn sq coordinates (ρ i) 0
    change (quadricChartCoordinate 1 e c E (ρ i)).degreeOf 0=1 at deg
    rw [zero,degreeOf_zero] at deg
    exact (by decide : (0:ℕ)≠1) deg
  have an (i) : a i≠0 := mul_ne_zero (au i).ne_zero (nonzeroCoord i)
  have adeg (i j) : (a i).degreeOf j=1 := by
    change (C (c (ρ i))*_ : A).degreeOf j=1
    rw [degreeOf_mul_eq (au i).ne_zero (nonzeroCoord i),degreeOf_C,zero_add]
    exact quadricTangentCoordinateAxisDegree ρ c live E η r δ ηn rn sq coordinates (ρ i) j
  have divides (i) : (a i)^2∣N-C (θ i)*L := by
    change (C (c (ρ i))*quadricChartCoordinate 1 e c E (ρ i))^2 ∣ N-C (θ i)*L
    rw [mul_pow]
    apply dvd_trans _ (roots i)
    have u : (C (c (ρ i)) : A)^2 ∣ 1 := ((au i).pow 2).dvd
    simpa only [one_mul] using mul_dvd_mul_right u
      ((quadricChartCoordinate 1 e c E (ρ i))^2)
  choose b hb using divides
  have bdeg (i j) : (b i).degreeOf j≤k-2 := by
    by_cases zero : b i=0
    · simp [zero]
    have g := (degreeOf_sub_le j N (C (θ i)*L)).trans (max_le_max le_rfl (degreeOf_C_mul_le L j _))
    rw [hb i,degreeOf_mul_eq (pow_ne_zero _ (an i)) zero,degreeOf_pow_eq _ _ _ (an i),adeg] at g
    have up := g.trans (axis j)
    omega
  obtain ⟨N₀,Nhom,Nval⟩ := quadricSegreHomogeneousLift N k (fun j => (le_max_left ..).trans (axis j))
  obtain ⟨L₀,Lhom,Lval⟩ := quadricSegreHomogeneousLift L k (fun j => (le_max_right ..).trans (axis j))
  choose B₀ Bhom Bval using fun j => quadricSegreHomogeneousLift (b j) (k-2) (bdeg j)
  let T := E.toLinearMap.comp (quadricTangentLeftVector ρ c)
  let P₀ := segreSectionPull T
  let f (j : Fin 5) := (quadricLeftLinearCoordinate e c (ρ j)).comp E.symm.toLinearMap
  let H (j : Fin 5) : P := C (c (ρ j))*linearCoordinateEquation (f j)
  have hHom (j : Fin 5) : (H j).IsHomogeneous 1 := by
    simp only [H,linearCoordinateEquation]
    exact (isHomogeneous_C (Fin 4) (c (ρ j))).mul (fibreCentreLinearEquationHom _)
  have hVal (j : Fin 5) : quadricSegreDehomogenize (H j)=a j := by
    rw [map_mul,show quadricSegreDehomogenize (C (c (ρ j)))=C (c (ρ j)) from quadricSegreDehomogenize.commutes _]
    exact congrArg (fun F : A => C (c (ρ j))*F) (coordinateViaLinearPolynomial 1 e c E (ρ j)).symm
  have hEval (j : Fin 5) (x : V) (sum : (∑ i,x i)=0) : aeval (T x) (H j)=x j := by
    have same := congrFun (quadricTangentNormalizeLeftVector ρ c live x sum) j
    rw [map_mul,aeval_C,Algebra.algebraMap_self_apply,linearCoordinateEquationEval]
    change c (ρ j)*quadricLeftLinearCoordinate e c (ρ j) (E.symm (E (quadricTangentLeftVector ρ c x)))=x j
    rw [E.symm_apply_apply]
    exact same
  have model (x : V) (sum : (∑ j,x j)=0) (q : quadricTangentNormalizedForm x=0) :
      T x 0*T x 3=T x 1*T x 2 := by
    apply sub_eq_zero.mp
    have eq := quadricTangentNormalizedDeterminant ρ c live E η r δ rn sq coordinates
      (quadricTangentLeftVector ρ c x)
    rw [quadricTangentNormalizeLeftVector ρ c live x sum,q,mul_zero] at eq
    exact eq
  have rootId (x : V) (sum : (∑ j,x j)=0) (q : quadricTangentNormalizedForm x=0) (j : Fin 5) :
      aeval x (P₀ N₀)-θ j*aeval x (P₀ L₀)=(x j)^2*aeval x (P₀ (B₀ j)) := by
    let g : P := N₀-C (θ j)*L₀-(H j)^2*B₀ j
    have left : (N₀-C (θ j)*L₀).IsHomogeneous k :=
      Nhom.sub (by simpa only [zero_add] using (isHomogeneous_C (Fin 4) (θ j)).mul Lhom)
    have right : ((H j)^2*B₀ j).IsHomogeneous k := by
      have deg : 2*1+(k-2)=k := by omega
      exact deg ▸ ((hHom j).pow 2).mul (Bhom j)
    have z : quadricSegreDehomogenize g=0 := by
      simp only [g,map_sub,map_mul,map_pow,hVal,Nval,Lval,Bval,
        show quadricSegreDehomogenize (C (θ j))=C (θ j) from quadricSegreDehomogenize.commutes _]
      exact sub_eq_zero.mpr (hb j)
    have ev := quadricSegreHomogeneousZero (left.sub right) z (T x) (model x sum q)
    change aeval (T x) g=0 at ev
    simp only [g,map_sub,map_mul,map_pow,aeval_C,Algebra.algebraMap_self_apply,hEval j x sum] at ev
    simpa only [P₀,segreSectionPullEval] using sub_eq_zero.mp ev
  have traceLive (j : Fin 5) : quadricTangentConicRestriction j (P₀ L₀)≠0 := by
    intro zero
    let I := Ideal.span {a j}
    have radicalDiv (g : A) (van : ∀ p : Fin 2 → ℂ, eval p (a j)=0 → eval p g=0) : a j∣g := by
      have h : g∈I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
        intro p hp
        exact van p (hp (a j) (Ideal.mem_span_singleton_self _))
      obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp h
      exact (squarefreeOfSmallAxisDegrees _ (an j) (fun i => (adeg j i).le)).isRadical m g
        (Ideal.mem_span_singleton.mp hm)
    have den (p : Fin 2 → ℂ) (on : eval p (a j)=0) : eval p L=0 := by
      let y := quadricAffineSegrePoint p
      let w := E.symm y
      let x := quadricTangentNormalize ρ c w
      have sum : (∑ i,x i)=0 := quadricTangentNormalizeSum ρ c live w
      have norm : T x=y := by
        change E (quadricTangentLeftVector ρ c x)=y
        rw [quadricTangentLeftVectorNormalize ρ c live w,E.apply_symm_apply]
      have form := quadricTangentNormalizedDeterminant ρ c live E η r δ rn sq coordinates w
      rw [E.apply_symm_apply] at form
      change y 0*y 3-y 1*y 2=η^2/2*quadricTangentNormalizedForm x at form
      have det : y 0*y 3-y 1*y 2=0 := by simp [y,quadricAffineSegrePoint]
      have q := (mul_eq_zero.mp (form.symm.trans det)).resolve_left (div_ne_zero (pow_ne_zero _ ηn) (by norm_num))
      have zeroJ : x j=0 := by
        have eq := hEval j x sum
        rw [norm,← segreDehomogenizeValue,hVal,aeval_eq_eval,on] at eq
        exact eq.symm
      have ev := quadricTangentConicRestrictionZero j (segreSectionPullHom T Lhom) zero x sum q zeroJ
      rw [show aeval x (P₀ L₀)=aeval (T x) L₀ from segreSectionPullEval T L₀ x,
        norm,← segreDehomogenizeValue,Lval,aeval_eq_eval] at ev
      exact ev
    have num (p : Fin 2 → ℂ) (on : eval p (a j)=0) : eval p N=0 := by
      have h := congrArg (eval p) (hb j)
      simpa only [map_sub,map_mul,map_pow,den p on,on,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,sub_zero] using h
    obtain ⟨Q,hQ⟩ := ((prim (radicalDiv N num) (radicalDiv L den)).dvd : a j ∣ (1:A))
    have Qn : Q≠0 := by intro z; rw [z,mul_zero] at hQ; exact one_ne_zero hQ
    have hDeg := congrArg (degreeOf (0:Fin 2)) hQ
    rw [degreeOf_one,degreeOf_mul_eq (an j) Qn,adeg] at hDeg
    omega
  refine ⟨⟨P₀ N₀,P₀ L₀,fun j => P₀ (B₀ j),segreSectionPullHom T Nhom,segreSectionPullHom T Lhom,
    fun j => segreSectionPullHom T (Bhom j),rootId,traceLive⟩,fun p => ?_⟩
  let y := quadricAffineSegrePoint p
  let x := quadricTangentNormalize ρ c (E.symm y)
  have norm : T x=y := by
    change E (quadricTangentLeftVector ρ c x)=y
    rw [quadricTangentLeftVectorNormalize ρ c live (E.symm y),E.apply_symm_apply]
  have value (G : P) : aeval x (P₀ G) = aeval p (quadricSegreDehomogenize G) := by
    rw [show aeval x (P₀ G)=aeval (T x) G from segreSectionPullEval T G x,norm,
      ← segreDehomogenizeValue]
  exact ⟨(value N₀).trans (congrArg (aeval p) Nval),(value L₀).trans (congrArg (aeval p) Lval)⟩

end
end SquareFreeQuintic
