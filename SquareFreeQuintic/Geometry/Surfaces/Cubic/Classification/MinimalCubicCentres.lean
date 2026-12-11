/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicResidual
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Two independent quadrics from singular quadrics at moving projection centres. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Poly₅" => MvPolynomial (Fin 5) ℂ
local notation "Lin" => homogeneousSubmodule (Fin 5) ℂ 1

private theorem livePoint (I : Ideal Poly₅) [I.IsPrime] {F : Poly₅} (out : F∉I) :
    ∃ z∈zeroLocus ℂ I,aeval z F≠0 := by
  by_contra! h
  apply out
  rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
  exact h

/-- It suffices to construct one nonzero quadric singular at each centre of
a fixed dense open of the cubic. A second centre can be chosen away from
a nonzero partial derivative of the first quadric. -/
theorem minimalCubicQuadricsAtCentres {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (ind : LinearIndependent ℂ x) (G : Poly₅) (live : G∉fibreCentreSurfaceIdeal x)
    (cones : ∀ z∈zeroLocus ℂ (fibreCentreSurfaceIdeal x),aeval z G≠0 →
      ∃ P : Poly₅,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval x P=0 ∧ ∀ i,aeval z (pderiv i P)=0) :
    ∃ P Q : Poly₅,P.IsHomogeneous 2 ∧ Q.IsHomogeneous 2 ∧ LinearIndependent ℂ ![P,Q] ∧
      aeval x P=0 ∧ aeval x Q=0 := by
  let I := fibreCentreSurfaceIdeal x
  obtain ⟨z,hz,gz⟩ := livePoint I live
  obtain ⟨P,pn,hP,vP,_⟩ := cones z hz gz
  obtain ⟨i,active⟩ : ∃ i,pderiv i P∉I := by
    by_contra! all
    have zero (i) : pderiv i P=0 := by
      have lin : (pderiv i P).IsHomogeneous 1 := hP.pderiv
      let L : Lin := ⟨pderiv i P,lin⟩
      have vanish := (fibreCentreSurfaceEquation x _ lin).mp (all i)
      have eqn : L=0 := (minimalCubicLinearForms x ind).1
        (show aeval x (pderiv i P)=aeval (R := ℂ) x 0 by simpa using vanish)
      exact congrArg Subtype.val eqn
    have deg := hP.totalDegree pn
    rw [eq_C_constantCoeff_of_forall_pderiv_eq_zero zero,totalDegree_C] at deg
    omega
  have nonzero : G*pderiv i P∉I := fun h => ((inferInstance : I.IsPrime).mem_or_mem h).elim live active
  obtain ⟨w,hw,values⟩ := livePoint I nonzero
  rw [map_mul,mul_ne_zero_iff] at values
  obtain ⟨Q,qn,hQ,vQ,sing⟩ := cones w hw values.1
  refine ⟨P,Q,hP,hQ,(LinearIndependent.pair_iff' pn).mpr ?_,vP,vQ⟩
  intro c eqn
  have cn : c≠0 := fun h => qn (by rw [←eqn,h,zero_smul])
  have bad := sing i
  rw [←eqn,smul_eq_C_mul,pderiv_C_mul,map_mul,aeval_C] at bad
  exact mul_ne_zero (by simpa using cn) values.2 bad

end
end SquareFreeQuintic
