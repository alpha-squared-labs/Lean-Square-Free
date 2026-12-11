/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A common right hyperplane avoiding finitely many generic points. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def genericRightHyperplane {h : ℕ} (z : ℂ) : BiPoly h :=
  ∑ i : Fin h, C (z^i.val)*X (.inr i)

theorem genericRightHyperplaneDegree {h : ℕ} (z : ℂ) :
    genericRightHyperplane (h := h) z ∈ coneDegreeSpace h (0,1) := by
  apply Submodule.sum_mem
  intro i _
  rw [← smul_eq_C_mul]
  exact (coneDegreeSpace h (0,1)).smul_mem _ (isWeightedHomogeneous_X ℂ coneBlockWeight (.inr i))

private theorem rightHyperplanePrimeBadSet {h : ℕ} (p : PrimeSpectrum (BiPoly h))
    (live : ∃ i : Fin h, X (.inr i)∉p.asIdeal) :
    {z : ℂ | genericRightHyperplane z∈p.asIdeal}.Finite := by
  classical
  let R := BiPoly h ⧸ p.asIdeal
  let q := Ideal.Quotient.mk p.asIdeal
  let y (i : Fin h) := q (X (.inr i))
  let P : Polynomial R := ∑ i : Fin h, Polynomial.monomial i.val (y i)
  have nonzero : P≠0 := by
    obtain ⟨i,hi⟩ := live
    have eq : P.coeff i.val = y i := by
      rw [show P=∑ i, Polynomial.monomial i.val (y i) from rfl,Polynomial.finsetSum_coeff,sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Polynomial.coeff_monomial,Fin.val_injective.ne hji.symm]
      · simp
    intro z
    apply hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change y i = 0
    rw [←eq,z,Polynomial.coeff_zero]
  have eval (z : ℂ) : P.eval (algebraMap ℂ R z) = q (genericRightHyperplane z) := by
    simp only [P,genericRightHyperplane,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_sum,map_mul,
      show ∀ c, q (C c) = algebraMap ℂ R c from fun _ => rfl,map_pow,y]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  refine ((P.roots.toFinset.finite_toSet).preimage (algebraMap ℂ R).injective.injOn).subset ?_
  intro z hz
  have zero : P.eval (algebraMap ℂ R z)=0 := (eval z).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr zero)

/-- The specified one-parameter family of right hyperplanes avoids all
finitely many supplied primes with a live right coordinate, at every
parameter off a finite set. -/
theorem genericRightHyperplaneAvoids {h : ℕ} (T : Finset (PrimeSpectrum (BiPoly h))) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad, ∀ p ∈ T,
      (∃ i : Fin h, X (.inr i)∉p.asIdeal) → genericRightHyperplane z∉p.asIdeal := by
  classical
  let G := T.filter (fun p => ∃ i : Fin h, X (.inr i)∉p.asIdeal)
  let bad := ⋃ p ∈ (G : Set (PrimeSpectrum (BiPoly h))), {z : ℂ | genericRightHyperplane z∈p.asIdeal}
  have fin : bad.Finite := G.finite_toSet.biUnion (fun p hp =>
    rightHyperplanePrimeBadSet p (mem_filter.mp hp).2)
  exact ⟨bad,fin,fun z hz p hp live zero =>
    hz (Set.mem_iUnion₂.mpr ⟨p,mem_filter.mpr ⟨hp,live⟩,zero⟩)⟩

end
end SquareFreeQuintic
