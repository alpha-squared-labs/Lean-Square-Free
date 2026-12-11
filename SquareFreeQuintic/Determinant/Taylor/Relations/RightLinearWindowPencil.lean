/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.MovingBoundary

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
open scoped Classical

private abbrev Index (h : ℕ) := (Fin h ⊕ Fin h) →₀ ℕ

private def shifted {h : ℕ} (l : ℕ) (m : Index h) (i : Fin h) : Fin (l+2*1+1) := Fin.ofNat (l+2*1+1) (m (.inl i)+2-2*m (.inr i))

private theorem termIndex {h l : ℕ} (m : Index h) (left : ∑ i, m (.inl i) = l) (right : ∑ i, m (.inr i) = 1) :
    ∃ k : Fin h, (∀ i, m (.inr i) = if i=k then 1 else 0) ∧
      ∀ i, (shifted l m i).val = m (.inl i)+(if i=k then 0 else 2) := by
  obtain ⟨k,h⟩ : ∃ k, 0 < m (.inr k) := by
    by_contra! bad; simp [fun i => Nat.eq_zero_of_le_zero (bad i)] at right
  rw [← add_sum_erase univ (fun i => m (.inr i)) (mem_univ k)] at right
  have row (i) : m (.inr i) = if i=k then 1 else 0 := by
    by_cases same : i=k
    · subst i; simp; omega
    · have le := single_le_sum (f := fun i => m (.inr i)) (fun _ _ => Nat.zero_le _) (mem_erase_of_ne_of_mem same (mem_univ i))
      simp [same]; omega
  refine ⟨k,row,fun i => ?_⟩
  have le := single_le_sum (f := fun i => m (.inl i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ub : m (.inl i)+2-2*m (.inr i) < l+2*1+1 := by omega
  unfold shifted
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ub,row]
  split_ifs <;> omega

private theorem groupIndex {h l : ℕ} (m : Index h) (left : ∑ i, m (.inl i) = l) (right : ∑ i, m (.inr i) = 1)
    (e : ExponentBox h l 1) :
    (∀ i, (m (.inl i):ℤ)-2*m (.inr i) = exponent (l := l) (s := 1) e i) ↔ shifted l m = e := by
  obtain ⟨k,row,col⟩ := termIndex m left right
  constructor
  · intro eqn
    funext i; apply Fin.ext
    have h := eqn i
    rw [exponent,row] at h
    rw [col]; split_ifs at * <;> push_cast at * <;> omega
  · rintro rfl i
    rw [exponent,col,row]; split_ifs <;> push_cast <;> omega

private theorem collected {h l : ℕ} (P : BiPoly h) (degree : bidegree P l 1) (q : Fin h → ℂ) (e : ExponentBox h l 1) :
    externalCoefficient P 1 q (exponent (l := l) (s := 1) e) =
      ∑ m ∈ P.support, if shifted l m = e then (∏ i, q i^m (.inr i))*P.coeff m else 0 := by
  simp only [externalCoefficient,Pi.one_apply,one_zpow,prod_const_one,one_mul,sum_filter]
  apply sum_congr rfl; intro m hm
  simp only [groupIndex m (degree m hm).1 (degree m hm).2]

/-- For a right-linear biform the time substitution has two layers. Both layers
use exactly the same shifted Laurent columns; the second weights each
right-hand row by its root. The identity holds before centering and over
any coefficient algebra, including polynomial-valued directions. -/
theorem rightLinearWindowPencil {h l : ℕ} {R : Type*} [CommRing R] (φ : ℂ →+* R) (P : BiPoly h)
    (degree : bidegree P l 1) (θ : Fin h → ℂ) (U : Fin h → R) (time : R) :
    let E := exponent (h := h) (l := l) (s := 1)
    let Y := fun i => (1-φ (θ i)*time)*∏ j ∈ univ.erase i, (U j)^2
    eval₂Hom φ (Sum.elim U Y) P =
      ∑ e : ExponentBox h l 1, (φ (boundaryCoefficient P 1 (E e))-time*φ (externalCoefficient P 1 θ (E e)))*
        ∏ i, (U i)^(e i).val := by
  intro E Y
  let mon (e : ExponentBox h l 1) := ∏ i, (U i)^(e i).val
  let weight (q : Fin h → ℂ) (m : Index h) := (∏ i, q i^m (.inr i))*P.coeff m
  have group (q : Fin h → ℂ) :
      ∑ e, φ (externalCoefficient P 1 q (E e))*mon e = ∑ m ∈ P.support, φ (weight q m)*mon (shifted l m) := by
    dsimp only [E]
    simp only [collected P degree q,map_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    rw [sum_eq_single (shifted l m)]
    · simp [weight]
    · intro e _ ne; simp [Ne.symm ne]
    · simp
  have first (e) : boundaryCoefficient P 1 (E e) = externalCoefficient P 1 1 (E e) := by
    simp [boundaryCoefficient,externalCoefficient]
  change _ = ∑ e, (_-time*_)*mon e
  simp_rw [sub_mul,first,mul_assoc]
  rw [sum_sub_distrib,← mul_sum,group,group,mul_sum,← sum_sub_distrib]
  conv_lhs => rw [P.as_sum,map_sum]
  apply sum_congr rfl; intro m hm
  obtain ⟨k,row,col⟩ := termIndex m (degree m hm).1 (degree m hm).2
  have er (f : Fin h → R) : (∏ i, f i^m (.inr i)) = f k := by simp [row,apply_ite]
  have coeff : (∏ i, θ i^m (.inr i)) = θ k := by simp [row,apply_ite]
  have prod : mon (shifted l m) = (∏ i, U i^m (.inl i))*∏ i ∈ univ.erase k, U i^2 := by
    simp only [mon,col,pow_add,prod_mul_distrib]
    congr 1
    rw [← mul_prod_erase univ (fun i => U i^(if i=k then 0 else 2)) (mem_univ k)]
    simp only [ite_true,pow_zero,one_mul]
    apply prod_congr rfl; intro i hi
    simp [ne_of_mem_erase hi]
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,er,weight,Pi.one_apply,one_pow,prod_const_one,one_mul,
    coeff,map_mul,prod,Y]
  ring

/-- For a (2,1) biform the time substitution has two layers. Both layers
use exactly the same shifted Laurent columns; the second weights each
right-hand row by its root. The identity holds before centering and over
any coefficient algebra, including polynomial-valued directions. -/
theorem quadraticWindowPencil {R : Type*} [CommRing R] (φ : ℂ →+* R) (P : BiPoly 4)
    (degree : bidegree P 2 1) (θ : Fin 4 → ℂ) (U : Fin 4 → R) (time : R) :
    let E := exponent (h := 4) (l := 2) (s := 1)
    let Y := fun i => (1-φ (θ i)*time)*∏ j ∈ univ.erase i, (U j)^2
    eval₂Hom φ (Sum.elim U Y) P =
      ∑ e : ExponentBox 4 2 1, (φ (boundaryCoefficient P 1 (E e))-time*φ (externalCoefficient P 1 θ (E e)))*
        ∏ i, (U i)^(e i).val := rightLinearWindowPencil φ P degree θ U time

/-- A homogeneous biform has Laurent degree l - 2s in every term. -/
theorem windowLaurentSlice {h l s : ℕ} (P : BiPoly h) (degree : bidegree P l s)
    (z q : Fin h → ℂ) (v : Fin h → ℤ) (outside : (∑ i, v i) ≠ (l:ℤ)-2*s) :
    externalCoefficient P z q v = 0 := by
  unfold externalCoefficient
  rw [sum_eq_zero,mul_zero]
  intro m hm
  obtain ⟨supp,eqn⟩ := mem_filter.mp hm
  obtain ⟨left,right⟩ := degree m supp
  exfalso; apply outside
  simp_rw [← eqn]
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,left,right]

/-- At a nonconstant (2,1) boundary exponent, one fixed root controls
the time coefficient throughout every moving family. -/
theorem quadraticWindowTimeAtPole (θ : Fin 4 → ℂ) (e : ExponentBox 4 2 1)
    (nonconstant : e ≠ fun _ => (2 : Fin 5)) :
    ∃ i, ∀ (P : BiPoly 4), bidegree P 2 1 → ∀ z,
      externalCoefficient P z θ (exponent (l := 2) (s := 1) e) =
      θ i*boundaryCoefficient P z (exponent (l := 2) (s := 1) e) := by
  by_cases pole : ∃ i, exponent (l := 2) (s := 1) e i < 0
  · obtain ⟨i,hi⟩ := pole
    exact ⟨i,fun P degree z => externalCoefficientAtPole P degree z θ _ i hi⟩
  push Not at pole
  refine ⟨0,fun P degree z => ?_⟩
  have off : (∑ i, exponent (l := 2) (s := 1) e i) ≠ (2:ℤ)-2*1 := by
    intro total
    norm_num at total
    apply nonconstant
    funext i
    have ub := single_le_sum (f := exponent (l := 2) (s := 1) e) (fun j _ => pole j) (mem_univ i)
    rw [total,exponent] at ub
    have lb := pole i
    rw [exponent] at lb
    apply Fin.ext; change (e i).val = 2; omega
  have van := windowLaurentSlice P degree z 1 _ off
  have first : boundaryCoefficient P z (exponent (l := 2) (s := 1) e) = 0 := by
    simpa [externalCoefficient,boundaryCoefficient] using van
  rw [windowLaurentSlice P degree z θ _ off,first,mul_zero]

end
end SquareFreeQuintic
