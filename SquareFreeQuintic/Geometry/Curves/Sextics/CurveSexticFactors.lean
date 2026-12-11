/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticNormalize
public import SquareFreeQuintic.Geometry.Curves.Poles.CurvePoleDegree

/-! The five marked critical values of a rational single-pole model. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- The five linear factors of the incidence equation supply all marked
critical values, and their degrees with the quartic cofactors give degree six. -/
theorem sexticCriticalInputOfFactors (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (p : ℚ[X]) (a b : Fin 5 → ℂ[X]) (left : ∀ i,(a i).natDegree=1)
    (right : ∀ i,(b i).natDegree=4)
    (inc : ∀ i,a i^2*b i=p.map (algebraMap ℚ ℂ)-C (θ i))
    (n : ℕ) (t : ℚ) (value : p.eval t=n) : sexticCriticalInput θ n := by
  let P := p.map (algebraMap ℚ ℂ)
  have deg := (curveSinglePoleDegrees θ distinct a b P 1 4 (by decide) (by decide) left right inc).1
  have degree : p.natDegree=6 :=
    (natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective p).symm.trans deg
  choose z root using fun i => exists_root_of_natDegree_eq_one (left i)
  have dz := (curvePoleDerivative θ distinct a b P inc).2
  refine ⟨p,degree,z,?_,?_,t,value⟩
  · intro i
    have eqn := congrArg (eval (z i)) (inc i)
    have hz : (a i).eval (z i)=0 := root i
    simp only [eval_mul,eval_pow,eval_sub,eval_C,hz,zero_pow (by decide : 2≠0),zero_mul] at eqn
    exact sub_eq_zero.mp eqn.symm
  · intro i
    have div := (Finset.dvd_prod_of_mem (f := a) (Finset.mem_univ i)).trans dz
    exact (root i).dvd div

end
end SquareFreeQuintic
