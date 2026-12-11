/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticRational
public import Mathlib.Algebra.Polynomial.Taylor

/-! Rational affine normalization of the sextic on the parameter line. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- The five critical values are fixed before the rational sextic and its input. -/
def sexticCriticalInput (θ : Fin 5 → ℂ) (n : ℕ) : Prop :=
  ∃ p : ℚ[X],p.natDegree=6 ∧ ∃ z : Fin 5 → ℂ,
    (∀ i,(p.map (algebraMap ℚ ℂ)).eval (z i)=θ i) ∧
    (∀ i,(p.map (algebraMap ℚ ℂ)).derivative.eval (z i)=0) ∧ ∃ t : ℚ,p.eval t=n

private theorem expandSix {R : Type*} [CommRing R] (p : R[X]) (deg : p.natDegree=6) :
    p=C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2+C (p.coeff 3)*X^3+
      C (p.coeff 4)*X^4+C (p.coeff 5)*X^5+C (p.coeff 6)*X^6 := by
  have h := p.as_sum_range_C_mul_X_pow' (show p.natDegree<7 by omega)
  simpa [Finset.sum_range_succ] using h

/-- Centering uses a rational translation. The sixth root of the leading
coefficient gives both the complex scale and a nonzero rational presentation
of the same normal form. -/
theorem sexticNormalizeCriticalInput (θ : Fin 5 → ℂ) (n : ℕ) (model : sexticCriticalInput θ n) :
    ∃ (c z : Fin 5 → ℂ) (a u : ℂ), (∀ i,sexticValue c (z i)=θ i) ∧
      (∀ i,sexticSlope c (z i)=0) ∧ a≠0 ∧ sexticRationalTerms c a ∧
      sexticRationalTerms c u ∧ sexticValue c u=n := by
  obtain ⟨p,dp,z,values,critical,t,value⟩ := model
  have top : p.coeff 6≠0 := by
    rw [←dp,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0<p.natDegree by omega))
  let h := -p.coeff 5/(6*p.coeff 6)
  let q := taylor h p
  have dq : q.natDegree=6 := (natDegree_taylor ..).trans dp
  have zero : q.coeff 5=0 := by
    have e := congrArg (fun v : ℚ[X] => (taylor h v).coeff 5) (expandSix p dp)
    simp only [taylor_apply,add_comp,mul_comp,C_comp,X_comp,pow_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow] at e
    norm_num [coeff_add,coeff_C,coeff_X,Nat.choose,h] at e
    dsimp only [q,taylor_apply,h]
    rw [e]
    field_simp [top]
    ring
  have tq : q.coeff 6≠0 := by
    rw [←dq,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0<q.natDegree by omega))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((q.coeff 6:ℚ):ℂ) (by norm_num : 0<6)
  have na : a≠0 := fun e => tq (by exact_mod_cast (show ((q.coeff 6:ℚ):ℂ)=0 by simpa [e] using ha.symm))
  let c (j : Fin 5) : ℂ := (q.coeff j.val:ℚ)/a^j.val
  have terms (r : ℚ) : sexticRationalTerms c (a*r) := by
    constructor
    · exact ⟨q.coeff 6*r^6,by rw [Rat.cast_mul,Rat.cast_pow,mul_pow,ha]⟩
    · intro j
      refine ⟨q.coeff j.val*r^j.val,?_⟩
      simp [c,mul_pow]
      field_simp [na]
  let Q := q.map (algebraMap ℚ ℂ)
  have rep := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (expandSix q dq)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,zero,map_zero,zero_mul,add_zero] at rep
  have scaled (v : ℂ) : sexticValue c (a*v)=Q.eval v := by
    change _=(q.map (algebraMap ℚ ℂ)).eval v
    rw [rep]
    simp [sexticValue,c,mul_pow,ha]
    field_simp [na]
    ring
  have slope (v : ℂ) : sexticSlope c (a*v)*a=Q.derivative.eval v := by
    change _=(q.map (algebraMap ℚ ℂ)).derivative.eval v
    rw [rep]
    simp [sexticSlope,c,derivative_add,derivative_mul,mul_pow]
    field_simp [na]
    ring_nf
    grind
  have translate : Q=(p.map (algebraMap ℚ ℂ)).comp (X+C (h:ℂ)) := by simp [Q,q,taylor_apply]
  have ev (v : ℂ) : Q.eval (v-h)=(p.map (algebraMap ℚ ℂ)).eval v := by simp [translate,eval_comp]
  have der (v : ℂ) : Q.derivative.eval (v-h)=(p.map (algebraMap ℚ ℂ)).derivative.eval v := by
    simp [translate,derivative_comp,eval_comp]
  refine ⟨c,(fun i => a*(z i-h)),a,a*((t-h:ℚ):ℂ),fun i => (scaled _).trans ((ev _).trans (values i)),?_,na,?_,terms _,?_⟩
  · intro i
    exact (mul_eq_zero.mp ((slope _).trans ((der _).trans (critical i)))).resolve_right na
  · simpa using terms 1
  · rw [scaled,Rat.cast_sub,ev]
    simpa [value] using Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℂ) t

end
end SquareFreeQuintic
