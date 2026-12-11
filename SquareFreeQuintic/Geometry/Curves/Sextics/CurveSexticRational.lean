/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticSupport

/-! Recovering one rational coordinate for all inputs of a fixed normal form. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- Rationality of the individual terms after the affine normalization of an
original rational polynomial, including its leading and constant terms. -/
def sexticRationalTerms (c : Fin 5 → ℂ) (u : ℂ) : Prop :=
  (∃ q : ℚ,(q:ℂ)=u^6) ∧ ∀ j : Fin 5,∃ q : ℚ,(q:ℂ)=c j*u^j.val

/-- All rational presentations of the same normal form use one rational
line. Its scale is chosen before the point or the original curve. -/
theorem sexticRationalRepresentative (θ c z : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (values : ∀ i,sexticValue c (z i)=θ i) (critical : ∀ i,sexticSlope c (z i)=0)
    (a : ℂ) (na : a≠0) (base : sexticRationalTerms c a) :
    ∃ p : ℚ[X], p.natDegree=6 ∧ ∀ u : ℂ,sexticRationalTerms c u →
      ∃ t : ℚ,((p.eval t:ℚ):ℂ)=sexticValue c u := by
  obtain ⟨⟨L,hL⟩,terms⟩ := base
  choose b hb using terms
  let p : ℚ[X] := C L*X^6+C (b 4)*X^4+C (b 3)*X^3+C (b 2)*X^2+C (b 1)*X+C (b 0)
  have top : L≠0 := fun h => pow_ne_zero 6 na (hL.symm.trans (by simp [h]))
  refine ⟨p,?_,?_⟩
  · dsimp only [p]; compute_degree!
  intro u term
  have power (j : Fin 5) (live : c j≠0) : ∃ q : ℚ,(q:ℂ)=(u/a)^j.val := by
    obtain ⟨k,hk⟩ := term.2 j
    refine ⟨k/b j,?_⟩
    rw [Rat.cast_div,hk,hb,div_pow,mul_div_mul_left _ _ live]
  obtain ⟨t,ht⟩ : ∃ q : ℚ,(q:ℂ)=u/a := by
    by_cases zero : u=0
    · exact ⟨0,by simp [zero]⟩
    have d := div_ne_zero zero na
    rcases sexticCriticalSupport θ c z distinct values critical with one | ⟨three,two|four⟩
    · simpa using power 1 one
    · obtain ⟨v,hv⟩ := power 3 three
      obtain ⟨w,hw⟩ := power 2 two
      refine ⟨v/w,?_⟩
      rw [Rat.cast_div,hv,hw]; change (u/a)^3/(u/a)^2=u/a
      field_simp
    · obtain ⟨v,hv⟩ := power 4 four
      obtain ⟨w,hw⟩ := power 3 three
      refine ⟨v/w,?_⟩
      rw [Rat.cast_div,hv,hw]; change (u/a)^4/(u/a)^3=u/a
      field_simp
  refine ⟨t,?_⟩
  simp only [p,eval_add,eval_mul,eval_pow,eval_X,eval_C,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,hL,hb,ht,sexticValue]
  change a^6*(u/a)^6+c 4*a^4*(u/a)^4+c 3*a^3*(u/a)^3+c 2*a^2*(u/a)^2+c 1*a^1*(u/a)+c 0*a^0=_
  field_simp

end
end SquareFreeQuintic
