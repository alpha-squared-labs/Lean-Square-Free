/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticCatalog
public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticNormalize
public import SquareFreeQuintic.Counting.Curves.CurveSexticLattice
public import Mathlib.Data.Set.Card.Arithmetic

/-! The count over the entire family, with the constant fixed before the
parameter line and the scale. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- The union of the integral values of all rational sextics with the five
given distinct critical values contributes at most a fixed sixth-root term. -/
theorem sexticCriticalInputCount (θ : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (A : ℝ) (pos : 0≤A) : ∃ B : ℝ,0<B ∧ ∀ X : ℝ,1≤X →
      ({n : ℕ | (n:ℝ)≤2*A*X ∧ sexticCriticalInput θ n}.ncard:ℝ)≤B*X^(1/6:ℝ) := by
  classical
  let S : Set (Fin 5 → ℂ) := {c | (∃ z : Fin 5 → ℂ,(∀ i,sexticValue c (z i)=θ i) ∧
    (∀ i,sexticSlope c (z i)=0)) ∧ ∃ a : ℂ,a≠0 ∧ sexticRationalTerms c a}
  have fin : S.Finite := (sexticCriticalCatalog θ distinct).subset (fun _ h => h.1)
  let : Fintype S := fin.fintype
  have represents (c : S) : ∃ p : ℚ[X],p.natDegree=6 ∧ ∀ u : ℂ,sexticRationalTerms c.val u →
      ∃ t : ℚ,((p.eval t:ℚ):ℂ)=sexticValue c.val u := by
    obtain ⟨⟨z,v,s⟩,a,live,base⟩ := c.property
    exact sexticRationalRepresentative θ c z distinct v s a live base
  choose p dp gives using represents
  choose B posB counts using fun c => curveSexticValueCount (p c) (dp c) A pos
  refine ⟨1+∑ c,B c,add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun c _ => (posB c).le)),?_⟩
  intro X one
  let vals (c : S) := curveSexticValues (p c) A X
  let U := ⋃ c ∈ (Finset.univ : Finset S), vals c
  have cover : {n : ℕ | (n:ℝ)≤2*A*X ∧ sexticCriticalInput θ n} ⊆ U := by
    rintro n ⟨hn,model⟩
    obtain ⟨c,z,a,u,v,s,na,base,term,eqn⟩ := sexticNormalizeCriticalInput θ n model
    let k : S := ⟨c,⟨⟨z,v,s⟩,a,na,base⟩⟩
    obtain ⟨t,ht⟩ := gives k u term
    apply Set.mem_iUnion₂.mpr
    exact ⟨k,Finset.mem_univ _,hn,t,by exact_mod_cast ht.trans eqn⟩
  have finite : U.Finite := (Set.finite_Iic ⌊2*A*X⌋₊).subset (by
    intro n mem
    obtain ⟨c,_,hn⟩ := Set.mem_iUnion₂.mp mem
    exact Nat.le_floor hn.1)
  have sum := (Set.ncard_le_ncard cover finite).trans (Finset.univ.set_ncard_biUnion_le vals)
  have cast : ({n : ℕ | (n:ℝ)≤2*A*X ∧ sexticCriticalInput θ n}.ncard:ℝ)≤∑ c,((vals c).ncard:ℝ) := by
    exact_mod_cast sum
  calc
    _ ≤ _ := cast
    _ ≤ ∑ c,B c*X^(1/6:ℝ) := Finset.sum_le_sum (fun c _ => counts c X one)
    _ ≤ _ := by rw [←Finset.sum_mul,add_mul]; linarith [Real.rpow_nonneg (zero_le_one.trans one) (1/6:ℝ)]

end
end SquareFreeQuintic
