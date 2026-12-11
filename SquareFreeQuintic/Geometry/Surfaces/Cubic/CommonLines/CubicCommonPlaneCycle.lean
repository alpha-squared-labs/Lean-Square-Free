/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! Compatibility of the plane sections along the common lines. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset

private theorem ratioOfSingularPlanePair (a b c d x y z : ℂ)
    (aLive : a ≠ 0) (bLive : b ≠ 0) (cLive : c ≠ 0) (dLive : d ≠ 0)
    (point : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (sum : x+y+z = 0)
    (first : z*(a*x+b*y) = 0) (second : x*(c*y+d*z) = 0) :
    b/a+c/d = 1 := by
  have zLive : z ≠ 0 := by
    intro zz
    have xy : x = 0 ∨ y = 0 := by
      simpa [zz,cLive,mul_eq_zero] using second
    have hx : x = 0 := xy.elim id (fun hy => by simpa [hy,zz] using sum)
    have hy : y = 0 := by simpa [hx,zz] using sum
    simp [hx,hy,zz] at point
  have f := (mul_eq_zero.mp first).resolve_left zLive
  have xLive : x ≠ 0 := by
    intro xx
    have yy : y = 0 := by simpa [xx,bLive,mul_eq_zero] using f
    exact zLive (by simpa [xx,yy] using sum)
  have g := (mul_eq_zero.mp second).resolve_left xLive
  have yLive : y ≠ 0 := by
    intro yy
    exact mul_ne_zero aLive xLive (by simpa [yy] using f)
  have fx : b/a = -x/y := (div_eq_div_iff aLive yLive).mpr (by linear_combination f)
  have gz : c/d = -z/y := (div_eq_div_iff dLive yLive).mpr (by linear_combination g)
  rw [fx,gz,←add_div,div_eq_iff yLive]
  linear_combination -sum

private theorem ratioPeriodThree (x y z t : ℂ) (yLive : y ≠ 0) (zLive : z ≠ 0)
    (tLive : t ≠ 0) (first : x+y⁻¹ = 1) (second : y+z⁻¹ = 1) (third : z+t⁻¹ = 1) :
    t = x := by
  field_simp [yLive] at first
  field_simp [zLive] at second
  field_simp [tLive] at third
  have hy : x*y = y-1 := by linear_combination first
  have hz : y*z = z-1 := by linear_combination second
  have hx : x*(z-1) = -1 := by
    calc
      x*(z-1) = x*(y*z) := by rw [hz]
      _ = (y-1)*z := by rw [←mul_assoc,hy]
      _ = -1 := by linear_combination hz
  have nz : z-1 ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at hx
    norm_num at hx
  apply mul_right_cancel₀ nz
  linear_combination third-hx

/-- The plane restrictions on a five-cycle cannot have a point with both
singular plane derivatives on every common line. -/
theorem cubicCommonPlaneCycleObstruction (A B : Fin 5 → ℂ) (aLive : ∀ p, A p ≠ 0)
    (bLive : ∀ p, B p ≠ 0) (compatible : ∀ p, B p = A (p+2))
    (singular : ∀ p : Fin 5, ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x+y+z = 0 ∧
      z*(A p*x+B p*y) = 0 ∧ x*(A (p+1)*y+B (p+1)*z) = 0) : False := by
  let r (p : Fin 5) := B p/A p
  have live (p : Fin 5) : r p ≠ 0 := div_ne_zero (bLive p) (aLive p)
  have recurrence (p : Fin 5) : r p+(r (p+1))⁻¹ = 1 := by
    obtain ⟨x,y,z,point,sum,first,second⟩ := singular p
    simpa only [r,inv_div] using ratioOfSingularPlanePair (A p) (B p) (A (p+1)) (B (p+1))
      x y z (aLive p) (bLive p) (aLive (p+1)) (bLive (p+1)) point sum first second
  have period (p : Fin 5) : r (p+3) = r p :=
    ratioPeriodThree (r p) (r (p+1)) (r (p+2)) (r (p+3)) (live _) (live _) (live _) (recurrence p)
      (by simpa only [add_assoc,show (1+1 : Fin 5) = 2 from rfl] using recurrence (p+1))
      (by simpa only [add_assoc,show (2+1 : Fin 5) = 3 from rfl] using recurrence (p+2))
  have step (p : Fin 5) : r (p+1) = r p := by
    have indices : (p+3)+3 = p+1 := by rw [add_assoc]; rfl
    exact (congrArg r indices.symm).trans ((period (p+3)).trans (period p))
  have constant (p : Fin 5) : r p = r 0 := by
    fin_cases p
    · rfl
    · exact step 0
    · exact (step 1).trans (step 0)
    · exact (step 2).trans ((step 1).trans (step 0))
    · exact (step 3).trans ((step 2).trans ((step 1).trans (step 0)))
  have power : r 0^5 = 1 := by
    calc
      r 0^5 = ∏ p : Fin 5, r 0 := by simp
      _ = ∏ p : Fin 5, r p := prod_congr rfl fun p _ => (constant p).symm
      _ = 1 := by
        have shift : (∏ p : Fin 5,A (p+2)) = ∏ p : Fin 5,A p :=
          Equiv.prod_comp (Equiv.addRight (2 : Fin 5)) A
        simp only [r,prod_div_distrib,compatible,shift]
        exact div_self (prod_ne_zero_iff.mpr fun p _ => aLive p)
  have quadratic : r 0^2-r 0+1 = 0 := by
    have equation : r 0+(r 0)⁻¹ = 1 := by simpa only [constant (0+1)] using recurrence 0
    field_simp [live 0] at equation
    linear_combination equation
  have cube : r 0^3 = -1 := by linear_combination (r 0+1)*quadratic
  have sixth : r 0^6 = 1 := by rw [show 6 = 3*2 from rfl,pow_mul,cube]; norm_num
  have one : r 0 = 1 := by
    calc
      r 0 = r 0^5*r 0 := by rw [power,one_mul]
      _ = r 0^6 := (pow_succ _ _).symm
      _ = 1 := sixth
  rw [one] at quadratic
  norm_num at quadratic

end SquareFreeQuintic
