/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Polynomial identities for the actual plane sections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

private theorem planeLiftAtZero {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 3 → R) :
    cubicCommonSpaceLift r c (Fin.cases 0 z) (r 0) = 0 := by
  have h := congrFun (cubicCommonSpaceLiftProjection r c (Fin.cases 0 z : Fin 4 → R)) (0 : Fin 4)
  rw [Function.comp_apply,show cubicCommonPlaneCoordinates r 0 = r 0 from rfl,Fin.cases_zero] at h
  exact h

private theorem evalPlaneCoordinates {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 3 → R) :
    (aeval z : P₃ →ₐ[ℂ] R) ∘ cubicCommonSpaceLift r c (Fin.cases 0 (X : Fin 3 → P₃)) =
      cubicCommonSpaceLift r c (Fin.cases 0 z) := by
  rw [cubicCommonSpaceLiftMap]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact aeval_X z j

set_option maxHeartbeats 1600000 in
/-- The factorization on the complex points of a coordinate plane holds
over any complex algebra satisfying the linear relation and the plane equation. -/
theorem cubicCommonPlaneRestriction {R : Type} [CommRing R] [Algebra ℂ R]
    (e r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0) (F : P₄) (A B : ℂ)
    (formula : ∀ w : Fin 5 → ℂ, w (r 0) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = w (r 1)*w (r 4)*(A*w (r 2)+B*w (r 3)))
    (w : Fin 5 → R) (zero : w (r 0) = 0) (onH : ∑ k,algebraMap ℂ R (c k)*w k = 0) :
    aeval (w ∘ cubicCommonPlaneCoordinates e) F =
      w (r 1)*w (r 4)*(algebraMap ℂ R A*w (r 2)+algebraMap ℂ R B*w (r 3)) := by
  let U := cubicCommonPlaneCoordinates e
  let V := cubicCommonPlaneCoordinates r
  let y := cubicCommonSpaceLift r c (Fin.cases 0 (X : Fin 3 → P₃))
  have ev {S : Type} [CommRing S] [Algebra ℂ S] (z : Fin 3 → S) :
      aeval z (aeval (y ∘ U) F) = aeval (cubicCommonSpaceLift r c (Fin.cases 0 z) ∘ U) F := by
    rw [comp_aeval_apply]
    change aeval ((aeval z : P₃ →ₐ[ℂ] S) ∘ (y ∘ U)) F = _
    rw [←Function.comp_assoc,show (aeval z : P₃ →ₐ[ℂ] S) ∘ y = _ from evalPlaneCoordinates r c z]
  have scale {S : Type} [CommRing S] [Algebra ℂ S] (z : Fin 3 → S) (j : Fin 5) :
      (aeval z : P₃ →ₐ[ℂ] S) (y j) = cubicCommonSpaceLift r c (Fin.cases 0 z) j :=
    congrFun (evalPlaneCoordinates r c z) j
  have identity : aeval (y ∘ U) F = y (r 1)*y (r 4)*(C A*y (r 2)+C B*y (r 3)) := by
    apply MvPolynomial.funext
    intro z
    let w' := cubicCommonSpaceLift r c (Fin.cases 0 z)
    have onH' : ∑ k,c k*w' k = 0 := by
      simpa only [Algebra.algebraMap_self,RingHom.id_apply] using
        cubicCommonSpaceLiftRelation r c live (Fin.cases 0 z)
    rw [←aeval_eq_eval,ev z]
    change aeval (w' ∘ U) F = _
    rw [formula w' (planeLiftAtZero r c z) onH']
    simp only [map_mul,map_add,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,scale,w']
  let z (j : Fin 3) := (w ∘ V) j.succ
  have tuple : Fin.cases 0 z = w ∘ V := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    change 0 = w (r 0)
    exact zero.symm
  have back : cubicCommonSpaceLift r c (Fin.cases 0 z) = w := by
    rw [tuple]
    exact cubicCommonSpaceLiftReconstruct r c live w onH
  have atZ := congrArg (aeval z : P₃ →ₐ[ℂ] R) identity
  change aeval z (aeval (y ∘ U) F) = aeval z _ at atZ
  rw [ev z,back] at atZ
  simpa only [map_mul,map_add,aeval_C,scale,back] using atZ

/-- In the fixed four-coordinate ring, the coordinate to be cut divides
the difference between the cubic and its three-factor plane restriction. -/
theorem cubicCommonPlanePolynomialCongruence
    (e r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0) (sourceLive : c (e 3) ≠ 0)
    (F : P₄) (A B : ℂ)
    (formula : ∀ w : Fin 5 → ℂ, w (r 0) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = w (r 1)*w (r 4)*(A*w (r 2)+B*w (r 3))) :
    let y := cubicCommonSpaceLift e c (X : Fin 4 → P₄)
    y (r 0) ∣ F - y (r 1)*y (r 4)*(C A*y (r 2)+C B*y (r 3)) := by
  intro y
  let I := Ideal.span {y (r 0)}
  let q := Ideal.Quotient.mkₐ ℂ I
  let w : Fin 5 → (P₄ ⧸ I) := q ∘ y
  have zero : w (r 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have onH : ∑ k,algebraMap ℂ (P₄ ⧸ I) (c k)*w k = 0 := by
    have sum := congrArg q (cubicCommonSpaceLiftRelation e c sourceLive (X : Fin 4 → P₄))
    simpa only [map_sum,map_mul,map_zero,AlgHom.commutes,w,Function.comp_apply] using sum
  have value : aeval (w ∘ cubicCommonPlaneCoordinates e) F = q F := by
    have coords : w ∘ cubicCommonPlaneCoordinates e = q ∘ (X : Fin 4 → P₄) := by
      change (q ∘ y) ∘ cubicCommonPlaneCoordinates e = _
      rw [Function.comp_assoc,cubicCommonSpaceLiftProjection]
    rw [coords]
    have eval := comp_aeval_apply (f := (X : Fin 4 → P₄)) q F
    rw [aeval_X_left_apply] at eval
    exact eval.symm
  have eqn := cubicCommonPlaneRestriction e r c live F A B formula w zero onH
  rw [value] at eqn
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (F - y (r 1)*y (r 4)*(C A*y (r 2)+C B*y (r 3))) = 0
  have qC (t : ℂ) : q (C t) = algebraMap ℂ (P₄ ⧸ I) t := q.commutes t
  simp only [map_sub,map_mul,map_add,qC]
  exact sub_eq_zero.mpr eqn

end
end SquareFreeQuintic
