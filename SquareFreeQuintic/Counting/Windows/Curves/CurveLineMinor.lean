/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveSampledDivisor

/-! A bounded integral minor recovering the projective parameter of the
linear block at every prime of good reduction, throughout a whole box. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Polynomial
noncomputable section

/-- An integral binary linear system without a geometric base point has two
coordinates whose cross product recovers the parameter determinant. The
nonzero integer multiplier is bounded by the coefficient height of the system. -/
theorem curveLineParameterMinor (U : Fin 5 → MvPolynomial (Fin 2) ℤ) (H : ℝ)
    (hom : ∀ i,(U i).IsHomogeneous 1)
    (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.aeval z (U i)≠0)
    (size : ∀ i j,|(((MvPolynomial.aeval ![Polynomial.X,1] (U i):ℤ[X]).coeff j:ℤ):ℝ)|≤H) :
    ∃ (i j : Fin 5) (D : ℤ),D≠0 ∧ |(D:ℝ)|≤2*H^2 ∧ ∀ s t v w : ℤ,
      MvPolynomial.eval ![s,t] (U i)*MvPolynomial.eval ![v,w] (U j)-
      MvPolynomial.eval ![s,t] (U j)*MvPolynomial.eval ![v,w] (U i)=D*(s*w-t*v) := by
  let p (i : Fin 5) : ℤ[X] := MvPolynomial.aeval ![Polynomial.X,1] (U i)
  let a (i) := (p i).coeff 1
  let b (i) := (p i).coeff 0
  have linear (i) : U i=MvPolynomial.C (a i)*MvPolynomial.X 0+MvPolynomial.C (b i)*MvPolynomial.X 1 := by
    have recover : (p i).homogenize 1=U i := homogenize_eq_of_isHomogeneous (hom i) rfl
    have pol : p i=Polynomial.C (a i)*Polynomial.X+Polynomial.C (b i) :=
      eq_X_add_C_of_natDegree_le_one (hom i).natDegree_aeval_X_one_le
    rw [←recover,pol,homogenize_add,homogenize_C_mul,homogenize_X one_ne_zero,homogenize_C]; simp
  obtain ⟨i,hit⟩ := free ![1,0] (fun h => one_ne_zero (congrFun h 0))
  have ai : a i≠0 := fun dead => hit (by simp [linear,dead])
  let z : Fin 2 → ℂ := ![-(b i:ℂ),(a i:ℂ)]
  obtain ⟨j,other⟩ := free z (fun h => ai (by
    have hz : (a i:ℂ)=0 := congrFun h 1
    exact_mod_cast hz))
  let D := a i*b j-a j*b i
  have nz : D≠0 := by
    intro zero
    apply other
    rw [linear]
    simp [z]
    exact_mod_cast (show -(a j*b i)+b j*a i=0 by dsimp only [D] at zero; linarith)
  refine ⟨i,j,D,nz,?_,?_⟩
  · dsimp only [D]
    push_cast
    calc
      _ ≤ |(a i:ℝ)*(b j:ℝ)|+|(a j:ℝ)*(b i:ℝ)| := abs_sub _ _
      _ ≤ H*H+H*H := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (size i 1) (size j 0) (abs_nonneg _) ((abs_nonneg _).trans (size i 1)))
          (mul_le_mul (size j 1) (size i 0) (abs_nonneg _) ((abs_nonneg _).trans (size j 1)))
      _ = _ := by ring
  · intro s t v w
    simp [linear,D]; ring

end
end SquareFreeQuintic
