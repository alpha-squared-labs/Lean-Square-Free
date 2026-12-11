/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-! Specializing a relation whose coefficients are rational functions of
the shared coordinates. Denominators used on the two charts must be nonzero. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

variable {R A B : Type*} [CommRing R] [Field A] [Field B]

/-- Pairs of values of the same fraction at the two generic points, with
a representative whose denominator is nonzero at both points. -/
private def jointFractions (v : R →+* A) (w : R →+* B) : Subring (A × B) where
  carrier := {x | ∃ p q : R, v q ≠ 0 ∧ w q ≠ 0 ∧ v p = x.1*v q ∧ w p = x.2*w q}
  one_mem' := ⟨1,1,by simp,by simp,by simp,by simp⟩
  zero_mem' := ⟨0,1,by simp,by simp,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨p,q,hq,kq,h,k⟩
    exact ⟨-p,q,hq,kq,by simp [h],by simp [k]⟩
  mul_mem' := by
    rintro x y ⟨a,b,hb,kb,e,f⟩ ⟨c,d,hd,kd,g,h⟩
    refine ⟨a*c,b*d,by simp [hb,hd],by simp [kb,kd],?_,?_⟩
    · change v (a*c) = (x.1*y.1)*v (b*d); rw [map_mul,map_mul,e,g]; ring
    · change w (a*c) = (x.2*y.2)*w (b*d); rw [map_mul,map_mul,f,h]; ring
  add_mem' := by
    rintro x y ⟨a,b,hb,kb,e,f⟩ ⟨c,d,hd,kd,g,h⟩
    refine ⟨a*d+c*b,b*d,by simp [hb,hd],by simp [kb,kd],?_,?_⟩
    · change v (a*d+c*b) = (x.1+y.1)*v (b*d); simp only [map_add,map_mul,e,g]; ring
    · change w (a*d+c*b) = (x.2+y.2)*w (b*d); simp only [map_add,map_mul,f,h]; ring

private theorem jointInv {v : R →+* A} {w : R →+* B} {a : A} {b : B}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : (a,b) ∈ jointFractions v w) :
    (a⁻¹,b⁻¹) ∈ jointFractions v w := by
  obtain ⟨p,q,hu,hv,e,f⟩ := h
  change v p = a*v q at e
  change w p = b*w q at f
  exact ⟨q,p,e.trans_ne (mul_ne_zero ha hu),f.trans_ne (mul_ne_zero hb hv),
    by simp [e,ha],by simp [f,hb]⟩

/-- Images of a ratio of two polynomial coordinate expressions. -/
def sharedFraction (v : R →+* A) (w : R →+* B) (a : A) (b : B) : Prop :=
  ∃ p q : R, v q ≠ 0 ∧ w q ≠ 0 ∧ v p = a*v q ∧ w p = b*w q

/-- Suppose the target point satisfies all equations of the source point
and the shared parameters have matching fractional representatives. Then
every equation of the added coordinate over the generated field specializes. -/
theorem specializeAdjoinedRelation {C K : Type*} [Field C] [Field K] [Algebra C K]
    (S : Set K) (v : R →+* A) (w : R →+* B) (hker : RingHom.ker v ≤ RingHom.ker w)
    (f : K →+* A) (g : IntermediateField.adjoin C S →+* B)
    (const : ∀ c : C, sharedFraction v w (f (algebraMap C K c)) (g (algebraMap C _ c)))
    (parameters : ∀ t (ht : t ∈ S), sharedFraction v w (f t) (g ⟨t,IntermediateField.subset_adjoin C S ht⟩))
    (y : K) (z : B) (coord : sharedFraction v w (f y) z) (P : (IntermediateField.adjoin C S)[X])
    (zero : P.aeval y = 0) : P.eval₂ g z = 0 := by
  let E := IntermediateField.adjoin C S
  let T := jointFractions v w
  have base (a : E) : (f a.val,g a) ∈ T := by
    obtain ⟨a,ha⟩ := a
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => exact parameters x hx
    | algebraMap c => exact const c
    | add x y hx hy ih jh =>
      change (f (x+y),g ((⟨x,hx⟩ : E)+⟨y,hy⟩)) ∈ T
      simp only [map_add]; exact T.add_mem ih jh
    | mul x y hx hy ih jh =>
      change (f (x*y),g ((⟨x,hx⟩ : E)*⟨y,hy⟩)) ∈ T
      simp only [map_mul]; exact T.mul_mem ih jh
    | inv x hx ih =>
      change (f x⁻¹,g (⟨x,hx⟩ : E)⁻¹) ∈ T
      by_cases hz : x = 0
      · subst x; change (f (0:K)⁻¹,g (0:E)⁻¹) ∈ T
        simp only [inv_zero,map_zero]; exact T.zero_mem
      · simp only [map_inv₀]
        exact jointInv ((map_ne_zero f).mpr hz) ((map_ne_zero g).mpr (fun eqn => hz (congrArg Subtype.val eqn))) ih
  let φ := f.comp (algebraMap E K)
  have pair (p : E[X]) : (p.eval₂ φ (f y),p.eval₂ g z) ∈ T := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval₂_add]; exact T.add_mem hp hq
    | monomial n a =>
      simp only [eval₂_monomial]
      exact T.mul_mem (base a) (pow_mem (show (f y,z) ∈ T from coord) n)
  have e : P.eval₂ φ (f y) = 0 := by
    rw [← hom_eval₂,← aeval_def,zero,map_zero]
  obtain ⟨a,b,_,hb,eqn,eqn'⟩ := pair P
  change v a = P.eval₂ φ (f y)*v b at eqn
  change w a = P.eval₂ g z*w b at eqn'
  have va : v a = 0 := by simpa only [e,zero_mul] using eqn
  have wa : w a = 0 := hker va
  exact (mul_eq_zero.mp (eqn'.symm.trans wa)).resolve_right hb

end
end SquareFreeQuintic
