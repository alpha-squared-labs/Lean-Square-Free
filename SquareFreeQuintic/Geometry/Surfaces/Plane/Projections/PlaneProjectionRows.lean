/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencil
import Mathlib.Algebra.MvPolynomial.Rename

/-! The two right-linear rows defining the three-pair projection. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
private abbrev R := MvPolynomial (Fin 3) ℂ

/-- The linear equation in the right coordinates attached to three ternary forms. -/
def planeRightEquation (H : Fin 3 → MvPolynomial (Fin 3) ℂ) : BiPoly 3 :=
  ∑ i, rename Sum.inl (H i)*X (.inr i)

private theorem rowDegree {P : BiPoly 3} {l : ℕ} (hp : bidegree P l 1) :
    ∃ H : Fin 3 → R, (∀ i,(H i).IsHomogeneous l) ∧ P=planeRightEquation H := by
  classical
  have pick (m) (hm : m ∈ P.support) : ∃ t : Fin 3, ∀ i, m (.inr i) = if t=i then 1 else 0 := by
    let d := Finsupp.equivFunOnFinite.symm (fun i => m (.inr i))
    obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff d).mp (by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact (hp m hm).2)
    exact ⟨i,fun j => by simpa [d,Finsupp.single_apply] using DFunLike.congr_fun hi j⟩
  let t (m) := if h : m∈P.support then (pick m h).choose else 0
  have exp (m) (h : m ∈ P.support) (j) :
      m (.inr j) = if t m=j then 1 else 0 := by simpa only [t,dite_eq_left h] using (pick m h).choose_spec j
  let term (m : (Fin 3 ⊕ Fin 3) →₀ ℕ) : R := C (P.coeff m)*∏ i,X i^(m (.inl i))
  let H (i) := ∑ m ∈ P.support, if t m=i then term m else 0
  refine ⟨H,?_,?_⟩
  · intro i
    apply IsHomogeneous.sum
    intro m hm
    split_ifs
    · apply IsHomogeneous.C_mul
      exact (hp m hm).1 ▸ IsHomogeneous.prod univ _ _ (fun j _ => isHomogeneous_X_pow j (m (.inl j)))
    · exact isHomogeneous_zero _ _ _
  · have single (m) (hm : m∈P.support) :
        monomial m (P.coeff m) = rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (term m)*X (.inr (t m)) := by
      conv_lhs => rw [← aeval_X_left_apply (monomial m (P.coeff m))]
      simp only [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type,
        term,map_mul,map_prod,map_pow,rename_X,rename_C,algebraMap_eq]
      rw [show (∏ i : Fin 3, (X (.inr i) : BiPoly 3)^m (.inr i))=X (.inr (t m)) by
        simp [exp m hm,apply_ite]]
      ring
    conv_lhs => rw [P.as_sum]
    simp only [planeRightEquation,H,map_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    rw [sum_eq_single (t m)]
    · simpa using single m hm
    · intro j _ diff; simp [Ne.symm diff]
    · simp

/-- At a right-linear triple section the ambient row and the section row
generate its full two-scale image ideal. The ambient row entries are nonzero
constant multiples of the three coordinate squares, summing to zero after
the all-one inverse-square substitution. -/
theorem planeProjectedEquationRows {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (I : Fin 3 ↪ Fin 5) {P : BiPoly 3} {l : ℕ} (hp : sectionEquation D I P l 1) :
    ∃ (c : Fin 3 → ℂ) (H : Fin 3 → MvPolynomial (Fin 3) ℂ),
      (∀ i,c i≠0) ∧ (∑ i,c i)=0 ∧ (∀ i,(H i).IsHomogeneous l) ∧
      P=planeRightEquation H ∧
      imageIdeal D I=Ideal.span {planeRightEquation (fun i => C (c i)*X i^2),P} := by
  classical
  obtain ⟨H,deg,eqn⟩ := rowDegree hp.1
  let θ := D.θ ∘ I
  let w := incidenceWeight θ 0 1 2
  let c : Fin 3 → ℂ := ![-(1-w),-w,1]
  have distinct : Function.Injective θ := D.distinct.comp I.injective
  have ne (i j : Fin 3) (h : i≠j) := sub_ne_zero.mpr (distinct.ne h)
  have den := ne 1 0 (by decide)
  have live (i) : c i ≠ 0 := by
    fin_cases i
    · change -(1-(θ 2-θ 0)/(θ 1-θ 0)) ≠ 0
      intro z; field_simp [den] at z
      exact ne 2 1 (by decide) (by linear_combination z)
    · change -((θ 2-θ 0)/(θ 1-θ 0)) ≠ 0
      exact neg_ne_zero.mpr (div_ne_zero (ne 2 0 (by decide)) den)
    · exact one_ne_zero
  have rel : planeRightEquation (fun i => C (c i)*X i^2) = incidenceRelation θ 0 1 2 := by
    simp [planeRightEquation,incidenceRelation,productCoordinate,c,Fin.sum_univ_three,w]
    ring
  refine ⟨c,H,live,by simp [c,Fin.sum_univ_three]; ring,deg,eqn,?_⟩
  rw [hp.2.2,ambientIdeal_pivots D.θ I 0 1 (distinct.ne (by decide)),partialIncidenceIdeal,
    show ((univ : Finset (Fin 3)).erase 0).erase 1 = {2} by decide,coe_singleton,Set.image_singleton,
    rel,Ideal.span_insert]

end
end SquareFreeQuintic
