/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentHomogeneousPencil
import Mathlib.Tactic

/-! Conic restrictions in the two smallest bidegrees of the tangent pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "U" => Polynomial ℂ
local notation "T" => (Polynomial.X : U)
local notation "H" => (Polynomial.C (1/2:ℂ))
local notation "V" => Fin 5 → ℂ

private theorem tangentConicAffineFactors {R : Type*} [CommRing R] (i : Fin 5) (h t : R)
    (half : 2*h=1) : quadricTangentConicAffine i h t =
    ![-(h^2*(t-1)^2),h^2*(t+1)^2,-h*t*(t+1),0,h*t*(t-1)] ∘ Equiv.addRight (3-i) := by
  have left : (1-t)*h = -h*(t-1) := by ring
  have right : t+(1-t)*h = h*(t+1) := by linear_combination -t*half
  unfold quadricTangentConicAffine quadricTangentConicVector
  congr 1
  funext j
  fin_cases j
  · change -(((1-t)*h)^2)=-(h^2*(t-1)^2)
    rw [left]
    ring
  · change (t+(1-t)*h)^2=h^2*(t+1)^2
    rw [right]
    ring
  · change -t*(t+(1-t)*h)=-h*t*(t+1)
    rw [right]
    ring
  · rfl
  · change -t*((1-t)*h)=h*t*(t-1)
    rw [left]
    ring

private theorem tangentShiftApply (a j : Fin 5) : Equiv.addRight a j=j+a := rfl

private def tangentConicCoordinate (i j : Fin 5) : U :=
  quadricTangentConicRestriction i (X j)

private theorem tangentConicCoordinateFactors (i j : Fin 5) :
    tangentConicCoordinate i j =
      (![-(H^2*(T-1)^2),H^2*(T+1)^2,-H*T*(T+1),0,H*T*(T-1)] : Fin 5 → U) (j+(3-i)) := by
  have half : 2*(H:U)=1 := by
    rw [← Polynomial.C_ofNat,← Polynomial.C_mul]
    norm_num
  simpa only [tangentConicCoordinate,quadricTangentConicRestriction,aeval_X,Function.comp_apply,
    tangentShiftApply] using congrFun (tangentConicAffineFactors i H T half) j

private theorem tangentConicRootIdentity {θ : V} {k : ℕ} (P : QuadricTangentHomogeneousPencil θ k)
    (i j : Fin 5) :
    quadricTangentConicRestriction i P.numerator - Polynomial.C (θ j)*quadricTangentConicRestriction i P.denominator =
      (tangentConicCoordinate i j)^2*quadricTangentConicRestriction i (P.cofactor j) := by
  apply Polynomial.funext
  intro t
  have on := quadricTangentConicOn i t ((1-t)*(1/2:ℂ))
  simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    tangentConicCoordinate,quadricTangentConicRestrictionValue,aeval_X] using
    P.rootIdentity (quadricTangentConicAffine i (1/2:ℂ) t) on.1 on.2.1 j

private def tangentConicDegreeFiveFactor : U := T^2*(T-1)^4*(T+1)^4

private theorem tangentConicDenominatorFactorization {θ : V} {k : ℕ} (distinct : Function.Injective θ)
    (P : QuadricTangentHomogeneousPencil θ k) (i : Fin 5) :
    ∃ G : U, G≠0 ∧ quadricTangentConicRestriction i P.denominator = tangentConicDegreeFiveFactor*G ∧
      10+G.natDegree≤2*k := by
  let L := quadricTangentConicRestriction i P.denominator
  have coordinateZero : tangentConicCoordinate i i=0 := by
    rw [tangentConicCoordinateFactors,show i+(3-i)=3 by abel]
    rfl
  have time : quadricTangentConicRestriction i P.numerator = Polynomial.C (θ i)*L := by
    have eq := tangentConicRootIdentity P i i
    rw [coordinateZero,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at eq
    exact sub_eq_zero.mp eq
  have rootSquare (j : Fin 5) (ne : i≠j) : (tangentConicCoordinate i j)^2∣L := by
    have eq := tangentConicRootIdentity P i j
    rw [time,← sub_mul,← Polynomial.C_sub] at eq
    exact ((IsUnit.mk0 _ (sub_ne_zero.mpr (distinct.ne ne))).map Polynomial.C).dvd_mul_left.mp
      ⟨_,eq⟩
  have left : (T-1)^2∣tangentConicCoordinate i (i+2) := by
    rw [tangentConicCoordinateFactors,show i+2+(3-i)=0 by abel]
    refine ⟨-(H^2),?_⟩
    change -(H^2*(T-1)^2)=(T-1)^2*-(H^2)
    ring
  have right : (T+1)^2∣tangentConicCoordinate i (i+3) := by
    rw [tangentConicCoordinateFactors,show i+3+(3-i)=1 by abel]
    exact ⟨H^2,mul_comm _ _⟩
  have middle : T∣tangentConicCoordinate i (i+4) := by
    rw [tangentConicCoordinateFactors,show i+4+(3-i)=2 by abel]
    refine ⟨-H*(T+1),?_⟩
    change -H*T*(T+1)=T*(-H*(T+1))
    ring
  have apart (a : Fin 5) (live : a≠0) : i≠i+a := by
    intro eq
    exact live (add_left_cancel (show i+a=i+0 by simpa using eq.symm))
  let roots : Fin 3 → ℂ := ![1,-1,0]
  let orders : Fin 3 → ℕ := ![4,4,2]
  let f (j : Fin 3) := (T-Polynomial.C (roots j))^(orders j)
  have injective : Function.Injective roots := by
    intro j l eq
    fin_cases j <;> fin_cases l <;> first | rfl | norm_num [roots] at eq
  have each (j : Fin 3) : f j∣L := by
    fin_cases j
    · change (T-Polynomial.C (1:ℂ))^4∣L
      rw [Polynomial.C_1,show (4:ℕ)=2*2 by decide,pow_mul]
      exact (pow_dvd_pow_of_dvd left 2).trans (rootSquare _ (apart 2 (by decide)))
    · change (T-Polynomial.C (-1:ℂ))^4∣L
      rw [map_neg,Polynomial.C_1,sub_neg_eq_add,show (4:ℕ)=2*2 by decide,pow_mul]
      exact (pow_dvd_pow_of_dvd right 2).trans (rootSquare _ (apart 3 (by decide)))
    · change (T-Polynomial.C (0:ℂ))^2∣L
      rw [Polynomial.C_0,sub_zero]
      exact (pow_dvd_pow_of_dvd middle 2).trans (rootSquare _ (apart 4 (by decide)))
  have product : (∏ j,f j)=tangentConicDegreeFiveFactor := by
    rw [Fin.prod_univ_three]
    change (T-Polynomial.C (1:ℂ))^4*(T-Polynomial.C (-1:ℂ))^4*(T-Polynomial.C (0:ℂ))^2=_
    simp only [Polynomial.C_1,map_neg,sub_neg_eq_add,Polynomial.C_0,sub_zero,tangentConicDegreeFiveFactor]
    ring
  have monic (j : Fin 3) : (f j).Monic := (Polynomial.monic_X_sub_C _).pow _
  have factorLive : tangentConicDegreeFiveFactor≠0 :=
    product ▸ Finset.prod_ne_zero_iff.mpr (fun j _ => (monic j).ne_zero)
  have factorDegree : tangentConicDegreeFiveFactor.natDegree=10 := by
    rw [← product,Polynomial.natDegree_prod _ _ (fun j _ => (monic j).ne_zero)]
    simp only [f,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
    rfl
  have divides : tangentConicDegreeFiveFactor∣L := product ▸ Fintype.prod_dvd_of_coprime
    (fun j l ne => (Polynomial.pairwise_coprime_X_sub_C injective ne).pow) each
  obtain ⟨G,eq⟩ := divides
  have Glive : G≠0 := by
    intro zero
    rw [zero,mul_zero] at eq
    exact P.restrictionLive i eq
  have degree : L.natDegree≤2*k := quadricTangentConicRestrictionDegree i P.denominatorHom
  rw [eq,Polynomial.natDegree_mul factorLive Glive,factorDegree] at degree
  exact ⟨G,Glive,eq,degree⟩

private theorem tangentConicDegreeFiveDenominator {θ : V} (distinct : Function.Injective θ)
    (P : QuadricTangentHomogeneousPencil θ 5) (i : Fin 5) :
    ∃ ell : ℂ, ell≠0 ∧ quadricTangentConicRestriction i P.denominator = Polynomial.C ell*tangentConicDegreeFiveFactor := by
  obtain ⟨G,Glive,eq,degree⟩ := tangentConicDenominatorFactorization distinct P i
  have constant := Polynomial.eq_C_of_natDegree_eq_zero (show G.natDegree=0 by omega)
  have valueLive : G.coeff 0≠0 := by
    intro zero
    rw [zero,Polynomial.C_0] at constant
    exact Glive constant
  exact ⟨G.coeff 0,valueLive,eq.trans ((congrArg (tangentConicDegreeFiveFactor*·) constant).trans (mul_comm _ _))⟩

private theorem tangentConicCofactorRestriction {θ : V} (P : QuadricTangentHomogeneousPencil θ 5)
    (i j : Fin 5) (ell : ℂ) (den : quadricTangentConicRestriction i P.denominator =
      Polynomial.C ell*tangentConicDegreeFiveFactor) (G : U)
    (factor : tangentConicDegreeFiveFactor = (tangentConicCoordinate i j)^2*G) :
    quadricTangentConicRestriction i (P.cofactor j) = Polynomial.C ((θ i-θ j)*ell)*G := by
  have coordinateZero : tangentConicCoordinate i i=0 := by
    rw [tangentConicCoordinateFactors,show i+(3-i)=3 by abel]
    rfl
  have time := tangentConicRootIdentity P i i
  rw [coordinateZero,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at time
  have eq := tangentConicRootIdentity P i j
  rw [sub_eq_zero.mp time,← sub_mul,den,← mul_assoc,← Polynomial.C_sub,← Polynomial.C_mul,factor] at eq
  have coordLive : tangentConicCoordinate i j≠0 := by
    intro zero
    rw [zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at factor
    have val := congrArg (Polynomial.eval (2:ℂ)) factor
    norm_num [tangentConicDegreeFiveFactor] at val
  refine mul_left_cancel₀ (pow_ne_zero 2 coordLive) ?_
  exact eq.symm.trans (mul_left_comm _ _ _)

private theorem tangentConicAdjacentValues {θ : V} (P : QuadricTangentHomogeneousPencil θ 5)
    (ell₃ ell₄ : ℂ)
    (den₃ : quadricTangentConicRestriction 3 P.denominator = Polynomial.C ell₃*tangentConicDegreeFiveFactor)
    (den₄ : quadricTangentConicRestriction 4 P.denominator = Polynomial.C ell₄*tangentConicDegreeFiveFactor) :
    (θ 3-θ 2)*ell₃ = -((θ 4-θ 2)*ell₄) ∧
    (θ 4-θ 0)*ell₄ = -((θ 3-θ 0)*ell₃) := by
  let v := quadricTangentConicAffine 3 (1/2:ℂ)
  let w := quadricTangentConicAffine 4 (1/2:ℂ)
  have shift (j : Fin 5) : j+(3-4)=(![4,0,1,2,3]:Fin 5 → Fin 5) j := by
    fin_cases j <;> decide
  have centre₂ : v 0 = (-1/4:ℂ) • w (-1) := by
    funext j
    simp only [v,w,quadricTangentConicAffine,quadricTangentConicVector,Function.comp_apply,tangentShiftApply,
      shift,sub_self,add_zero,Pi.smul_apply,smul_eq_mul]
    fin_cases j <;> norm_num [quadricTangentConicBase]
  have centre₀ : w 0 = (-1/4:ℂ) • v 1 := by
    funext j
    simp only [v,w,quadricTangentConicAffine,quadricTangentConicVector,Function.comp_apply,tangentShiftApply,
      shift,sub_self,add_zero,Pi.smul_apply,smul_eq_mul]
    fin_cases j <;> norm_num [quadricTangentConicBase]
  have half : 2*(H:U)=1 := by
    rw [← Polynomial.C_ofNat,← Polynomial.C_mul]
    norm_num
  have four : (4:U)*H^2=1 := by linear_combination (2*H+1)*half
  have sixteen : (16:U)*(H^2)^2=1 := by
    linear_combination (4*H^2+1)*four
  have f₃₂ : tangentConicDegreeFiveFactor = (tangentConicCoordinate 3 2)^2 *
      (4*(T-1)^4*(T+1)^2) := by
    rw [tangentConicCoordinateFactors]
    change tangentConicDegreeFiveFactor=(-H*T*(T+1))^2*(4*(T-1)^4*(T+1)^2)
    unfold tangentConicDegreeFiveFactor
    linear_combination -(T^2*(T-1)^4*(T+1)^4)*four
  have f₄₂ : tangentConicDegreeFiveFactor = (tangentConicCoordinate 4 2)^2 *
      (16*T^2*(T-1)^4) := by
    rw [tangentConicCoordinateFactors]
    change tangentConicDegreeFiveFactor=(H^2*(T+1)^2)^2*(16*T^2*(T-1)^4)
    unfold tangentConicDegreeFiveFactor
    linear_combination -(T^2*(T-1)^4*(T+1)^4)*sixteen
  have f₄₀ : tangentConicDegreeFiveFactor = (tangentConicCoordinate 4 0)^2 *
      (4*(T-1)^2*(T+1)^4) := by
    rw [tangentConicCoordinateFactors]
    change tangentConicDegreeFiveFactor=(H*T*(T-1))^2*(4*(T-1)^2*(T+1)^4)
    unfold tangentConicDegreeFiveFactor
    linear_combination -(T^2*(T-1)^4*(T+1)^4)*four
  have f₃₀ : tangentConicDegreeFiveFactor = (tangentConicCoordinate 3 0)^2 *
      (16*T^2*(T+1)^4) := by
    rw [tangentConicCoordinateFactors]
    change tangentConicDegreeFiveFactor=(-(H^2*(T-1)^2))^2*(16*T^2*(T+1)^4)
    unfold tangentConicDegreeFiveFactor
    linear_combination -(T^2*(T-1)^4*(T+1)^4)*sixteen
  have compare₂ := congrArg (fun x : V => aeval x (P.cofactor 2)) centre₂
  rw [(P.cofactorHom 2).aeval_smul_of_algebra,smul_eq_mul] at compare₂
  change aeval (v 0) (P.cofactor 2)=(-1/4:ℂ)^3*aeval (w (-1)) (P.cofactor 2) at compare₂
  rw [← quadricTangentConicRestrictionValue 3,← quadricTangentConicRestrictionValue 4,
    tangentConicCofactorRestriction P 3 2 ell₃ den₃ _ f₃₂,
    tangentConicCofactorRestriction P 4 2 ell₄ den₄ _ f₄₂] at compare₂
  have compare₀ := congrArg (fun x : V => aeval x (P.cofactor 0)) centre₀
  rw [(P.cofactorHom 0).aeval_smul_of_algebra,smul_eq_mul] at compare₀
  change aeval (w 0) (P.cofactor 0)=(-1/4:ℂ)^3*aeval (v 1) (P.cofactor 0) at compare₀
  rw [← quadricTangentConicRestrictionValue 4,← quadricTangentConicRestrictionValue 3,
    tangentConicCofactorRestriction P 4 0 ell₄ den₄ _ f₄₀,
    tangentConicCofactorRestriction P 3 0 ell₃ den₃ _ f₃₀] at compare₀
  norm_num [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_add] at compare₂ compare₀
  exact ⟨by linear_combination compare₂/4,by linear_combination compare₀/4⟩

/-- No degree-five homogeneous tangent pencil with distinct root values can
satisfy the same five square divisibilities and have live conic restrictions. -/
theorem quadricTangentDegreeFiveImpossible (θ : V) (distinct : Function.Injective θ) :
    ¬ Nonempty (QuadricTangentHomogeneousPencil θ 5) := by
  rintro ⟨P⟩
  obtain ⟨ell₃,live₃,den₃⟩ := tangentConicDegreeFiveDenominator distinct P 3
  obtain ⟨ell₄,_,den₄⟩ := tangentConicDegreeFiveDenominator distinct P 4
  obtain ⟨first,second⟩ := tangentConicAdjacentValues P ell₃ ell₄ den₃ den₄
  have zero : (θ 2-θ 0)*(θ 3-θ 4)*ell₃=0 := by
    linear_combination (θ 4-θ 0)*first-(θ 4-θ 2)*second
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (distinct.ne (by decide)))
    (sub_ne_zero.mpr (distinct.ne (by decide)))) live₃) zero

/-- In bidegree `(6,6)`, the five conic denominators each have the same
forced factors of total degree ten and at most two further degrees. -/
theorem quadricTangentDegreeSixConicRestriction {θ : V} (distinct : Function.Injective θ)
    (P : QuadricTangentHomogeneousPencil θ 6) (i : Fin 5) :
    ∃ G : U, G≠0 ∧ G.natDegree≤2 ∧ quadricTangentConicRestriction i P.denominator = T^2*(T-1)^4*(T+1)^4*G := by
  obtain ⟨G,live,eq,degree⟩ := tangentConicDenominatorFactorization distinct P i
  exact ⟨G,live,by omega,eq⟩

end
end SquareFreeQuintic
