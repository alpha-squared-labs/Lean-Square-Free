/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveBinaryResultant
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic

/-! A bounded choice of integer combinations of the five coordinate forms. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

private theorem smallNonRoot (p : ℂ[X]) (nz : p≠0) :
    ∃ q : ℕ,q≤p.natDegree ∧ p.eval (q:ℂ)≠0 := by
  classical
  by_contra! bad
  let S := (range (p.natDegree+1)).image (fun j : ℕ => (j:ℂ))
  have incl : S⊆p.roots.toFinset := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (bad j (by simpa using mem_range.mp hj)))
  have count := (card_le_card incl).trans ((Multiset.toFinset_card_le _).trans p.card_roots')
  simp [S,card_image_of_injective _ Nat.cast_injective] at count

/-- At the roots of the full-degree coordinate P we may choose the same q.
The coefficients 1,q,…,q⁴ depend in size only on the block degree. -/
theorem curveSmallSeparatingCombination (A : Fin 5 → ℤ[X]) (i : Fin 5) (d : ℕ)
    (hd : 0<d) (degree : (A i).natDegree=d)
    (free : ∀ z : ℂ,∃ j,aeval z (A j)≠0) :
    ∃ q : ℕ,q≤4*d ∧ ∀ z : ℂ,aeval z (A i)=0 →
      aeval z (∑ j : Fin 5,((q:ℤ)^j.val) • A j)≠0 := by
  classical
  let P := (A i).map (Int.castRingHom ℂ)
  have deg : P.natDegree=d := (natDegree_map_eq_of_injective Int.cast_injective _).trans degree
  have nz : P≠0 := fun h => by simp [h] at deg; omega
  let roots := P.roots.toFinset
  let g (z : ℂ) := Polynomial.ofFn 5 (fun j => aeval z (A j))
  have nonzero (z) : g z≠0 := by
    intro h
    obtain ⟨j,hj⟩ := free z
    have eqn := congrArg (fun f : ℂ[X] => f.coeff j.val) h
    exact hj (by simpa [g,Polynomial.ofFn_coeff_eq_val_of_lt] using eqn)
  have card : roots.card≤d := (Multiset.toFinset_card_le _).trans (P.card_roots'.trans_eq deg)
  let prod := ∏ z∈roots,g z
  have live : prod≠0 := prod_ne_zero_iff.mpr fun z _ => nonzero z
  have limit : prod.natDegree≤4*d := by
    rw [show prod=∏ z∈roots,g z from rfl,Polynomial.natDegree_prod _ _ (fun z _ => nonzero z)]
    calc
      _ ≤ ∑ _z∈roots,4 := sum_le_sum fun z _ =>
        Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤5) _)
      _ = 4*roots.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ card
  obtain ⟨q,small,good⟩ := smallNonRoot prod live
  refine ⟨q,small.trans limit,fun z hz => ?_⟩
  have hit : z∈roots := Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (by simpa [P,IsRoot,eval_map,aeval_def] using hz))
  have value : (g z).eval (q:ℂ)≠0 := by
    intro h
    apply good
    rw [show prod=∏ z∈roots,g z from rfl,eval_prod]
    exact prod_eq_zero hit h
  simpa [g,ofFn_eq_sum_monomial,eval_finsetSum,eval_monomial,smul_eq_mul,mul_comm] using value

/-- The full-degree coordinate and the bounded combination have a nonzero
integer resultant taken in the formal degree d, even if the combination
loses its leading term. -/
theorem curveNonzeroResultant (A : Fin 5 → ℤ[X]) (d : ℕ) (hd : 0<d)
    (degree : ∀ j,(A j).natDegree≤d) (infinity : ∃ i,(A i).natDegree=d)
    (free : ∀ z : ℂ,∃ i,aeval z (A i)≠0) :
    ∃ (i : Fin 5) (q : ℕ),q≤4*d ∧
      (A i).resultant (∑ j : Fin 5,((q:ℤ)^j.val) • A j) d d≠0 := by
  obtain ⟨i,exactDeg⟩ := infinity
  obtain ⟨q,small,avoid⟩ := curveSmallSeparatingCombination A i d hd exactDeg free
  let Q := ∑ j : Fin 5,((q:ℤ)^j.val) • A j
  have bound : Q.natDegree≤d := natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_smul_le ..).trans (degree j))
  have cop : IsCoprime ((A i).map (Int.castRingHom ℂ)) (Q.map (Int.castRingHom ℂ)) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases h : aeval z (A i)=0
    · have atQ : aeval z Q≠0 := avoid z h
      exact Or.inr (by simpa [aeval_def,eval₂_map] using atQ)
    · exact Or.inl (by simpa [aeval_def,eval₂_map] using h)
  have live := resultant_ne_zero _ _ cop
  rw [natDegree_map_eq_of_injective Int.cast_injective,natDegree_map_eq_of_injective Int.cast_injective,
      resultant_map_map] at live
  have actual : (A i).resultant Q≠0 := fun h => live (by rw [h,map_zero])
  have lead : (A i).coeff d≠0 := by
    rw [←exactDeg,←leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (fun h => by simp [h] at exactDeg; omega)
  refine ⟨i,q,small,?_⟩
  change (A i).resultant Q d d≠0
  calc
    (A i).resultant Q d d = (A i).resultant Q d (Q.natDegree+(d-Q.natDegree)) := by rw [Nat.add_sub_of_le bound]
    _ = (A i).coeff d^(d-Q.natDegree)*(A i).resultant Q d Q.natDegree := resultant_add_right_deg _ _ _ _ _ le_rfl
    _ ≠ 0 := mul_ne_zero (pow_ne_zero _ lead) (exactDeg ▸ actual)

end
end SquareFreeQuintic
