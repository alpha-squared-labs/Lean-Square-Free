/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! The degree of a primitive pencil restricted to the two lines of a split coordinate section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

private def polynomialInAxis (i : Fin 2) :
    A ≃ₐ[ℂ] Polynomial (MvPolynomial {j : Fin 2 // j ≠ i} ℂ) :=
  (renameEquiv ℂ (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft ℂ _)

private theorem polynomialInAxis_self (i : Fin 2) :
    polynomialInAxis i (X i) = Polynomial.X := by
  simp [polynomialInAxis,Equiv.optionSubtypeNe_symm_apply]

private theorem polynomialInAxis_other (i j : Fin 2) (h : j ≠ i) :
    polynomialInAxis i (X j) = Polynomial.C (X ⟨j,h⟩) := by
  simp [polynomialInAxis,Equiv.optionSubtypeNe_symm_apply,h]

/-- Set one affine coordinate to a constant and leave coordinate `i` as the parameter. -/
def quadricPencilRestrict (i : Fin 2) (a : ℂ) : A →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C a)

theorem quadricPencilRestrictDegree (i : Fin 2) (a : ℂ) (P : A) :
    (quadricPencilRestrict i a P).natDegree ≤ P.degreeOf i := by
  let f : MvPolynomial {j : Fin 2 // j ≠ i} ℂ →ₐ[ℂ] ℂ := aeval (fun _ => a)
  have restriction : (Polynomial.mapAlgHom f).comp (polynomialInAxis i).toAlgHom =
      quadricPencilRestrict i a := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i
    · subst j
      simp [quadricPencilRestrict,polynomialInAxis_self]
    · simp [quadricPencilRestrict,polynomialInAxis_other _ _ h,h,f]
  rw [← restriction]
  change (Polynomial.map f.toRingHom (polynomialInAxis i P)).natDegree ≤ P.degreeOf i
  rw [degreeOf_eq_natDegree]
  exact Polynomial.natDegree_map_le

theorem quadricPencilRestrictZero (i j : Fin 2) (apart : j ≠ i) (a : ℂ) (P : A) :
    quadricPencilRestrict i a P = 0 ↔ X j - C a ∣ P := by
  let B := MvPolynomial {k : Fin 2 // k ≠ j} ℂ
  let _ : Unique {k : Fin 2 // k ≠ j} :=
    ⟨⟨⟨i,apart.symm⟩⟩, fun k => Subtype.ext (show k.val = i by have := k.property; omega)⟩
  let f : B ≃ₐ[ℂ] Polynomial ℂ := uniqueAlgEquiv ℂ _
  let c : B := C a
  let ev : Polynomial B →ₐ[ℂ] B := (Polynomial.aeval (R := B) c).restrictScalars ℂ
  have restriction : f.toAlgHom.comp (ev.comp (polynomialInAxis j).toAlgHom) =
      quadricPencilRestrict i a := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases h : k = j
    · subst k
      change f (Polynomial.aeval c (polynomialInAxis j (X j))) = quadricPencilRestrict i a (X j)
      rw [polynomialInAxis_self,Polynomial.aeval_X]
      rw [show quadricPencilRestrict i a (X j) = Polynomial.C a by simp [quadricPencilRestrict,apart]]
      exact f.commutes a
    · have hi : k = i := by omega
      subst k
      change f (Polynomial.aeval c (polynomialInAxis j (X i))) = quadricPencilRestrict i a (X i)
      rw [polynomialInAxis_other _ _ apart.symm,Polynomial.aeval_C]
      simp only [quadricPencilRestrict,aeval_X]
      change eval₂ Polynomial.C (fun _ : {k : Fin 2 // k ≠ j} => Polynomial.X) (X ⟨i,apart.symm⟩) = _
      exact eval₂_X _ _ _
  have factor : polynomialInAxis j (X j - C a) = Polynomial.X - Polynomial.C c := by
    rw [map_sub,polynomialInAxis_self]
    exact congrArg (fun t => Polynomial.X - t) ((polynomialInAxis j).commutes a)
  have divides : X j - C a ∣ P ↔ polynomialInAxis j (X j - C a) ∣ polynomialInAxis j P :=
    ⟨map_dvd (polynomialInAxis j),fun h => by simpa using map_dvd (polynomialInAxis j).symm h⟩
  rw [← restriction,divides,factor]
  change f (Polynomial.aeval (R := B) c (polynomialInAxis j P)) = 0 ↔ _
  rw [map_eq_zero_iff _ f.injective, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  rfl

private theorem sumRootOrdersLeDegree (p : Polynomial ℂ) (live : p ≠ 0)
    (S : Finset (Fin 5)) (a : Fin 5 → ℂ) (injective : Function.Injective a) (orders : Fin 5 → ℕ)
    (dvd : ∀ j ∈ S, (Polynomial.X - Polynomial.C (a j)) ^ orders j ∣ p) :
    ∑ j ∈ S, orders j ≤ p.natDegree := by
  classical
  let U := (S.image a) ∪ p.roots.toFinset
  have order (j : Fin 5) (hj : j ∈ S) : orders j ≤ p.roots.count (a j) := by
    rw [Polynomial.count_roots]
    exact (Polynomial.le_rootMultiplicity_iff live).mpr (dvd j hj)
  calc
    ∑ j ∈ S, orders j ≤ ∑ j ∈ S, p.roots.count (a j) := sum_le_sum order
    _ = ∑ x ∈ S.image a, p.roots.count x := (sum_image (f := fun x => p.roots.count x) injective.injOn).symm
    _ ≤ ∑ x ∈ U, p.roots.count x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = p.roots.card := Multiset.sum_count_eq_card (fun x hx => mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- On the fixed coordinate line, every other root member forces its
specified power of the transverse linear factor into the restriction of `L`. -/
theorem quadricPencilRulingDegree (N L : A) (primitive : IsRelPrime N L)
    (θ u v : Fin 5 → ℂ) (roots : Function.Injective θ) (separate : Function.Injective u)
    (i : Fin 2) (j : Fin 2) (apart : j ≠ i) (k : Fin 5)
    (fixed : X j - C (v k) ∣ N - C (θ k) * L) (orders : Fin 5 → ℕ)
    (transverse : ∀ m, (X i - C (u m)) ^ orders m ∣ N - C (θ m) * L) :
    ∑ m ∈ univ.erase k, orders m ≤ L.degreeOf i := by
  classical
  let φ := quadricPencilRestrict i (v k)
  have vanish : φ (N - C (θ k) * L) = 0 :=
    (quadricPencilRestrictZero i j apart (v k) _).mpr fixed
  have lineN : φ N = Polynomial.C (θ k) * φ L := by
    simpa [map_sub, map_mul, sub_eq_zero, φ, quadricPencilRestrict] using vanish
  have live : φ L ≠ 0 := by
    intro hL
    have hN : φ N = 0 := by rw [lineN,hL,mul_zero]
    have unit := primitive ((quadricPencilRestrictZero i j apart (v k) _).mp hN)
      ((quadricPencilRestrictZero i j apart (v k) _).mp hL)
    have dead : φ (X j - C (v k)) = 0 := by simp [φ,quadricPencilRestrict,apart]
    exact not_isUnit_zero (dead ▸ unit.map φ)
  have powers (m : Fin 5) (hm : m ∈ univ.erase k) :
      (Polynomial.X - Polynomial.C (u m)) ^ orders m ∣ φ L := by
    have mapped := map_dvd φ (transverse m)
    have images : φ (X i - C (u m)) = Polynomial.X - Polynomial.C (u m) := by
      simp [φ,quadricPencilRestrict]
    have rhs : φ (N - C (θ m) * L) = Polynomial.C (θ k - θ m) * φ L := by
      rw [map_sub,map_mul,show φ (C (θ m)) = Polynomial.C (θ m) by simp [φ,quadricPencilRestrict],
        lineN,Polynomial.C_sub,sub_mul]
    rw [map_pow,images,rhs] at mapped
    have unit : IsUnit (Polynomial.C (θ k - θ m)) :=
      (IsUnit.mk0 _ (sub_ne_zero.mpr (roots.ne (mem_erase.mp hm).1.symm))).map Polynomial.C
    exact unit.dvd_mul_left.mp mapped
  exact (sumRootOrdersLeDegree (φ L) live (univ.erase k) u separate orders powers).trans
    (quadricPencilRestrictDegree i (v k) L)

/-- In the split coordinate sections, a combined root order of at least
three on each pair of lines forces total pencil degree at least twelve. -/
theorem quadricSplitPencilDegree (N L : A) (primitive : IsRelPrime N L)
    (θ : Fin 5 → ℂ) (roots : Function.Injective θ) (points : Fin 2 → Fin 5 → ℂ)
    (separate : ∀ i, Function.Injective (points i)) (orders : Fin 2 → Fin 5 → ℕ)
    (positive : ∀ i m, 0 < orders i m)
    (order : ∀ i m, (X i - C (points i m)) ^ orders i m ∣ N - C (θ m) * L)
    (combined : ∀ m, 3 ≤ orders 0 m + orders 1 m) :
    12 ≤ L.degreeOf 0 + L.degreeOf 1 := by
  classical
  have fixed (i : Fin 2) : X i - C (points i 0) ∣ N - C (θ 0) * L :=
    (dvd_pow_self _ (positive i 0).ne').trans (order i 0)
  have first := quadricPencilRulingDegree N L primitive θ (points 0) (points 1) roots (separate 0)
    0 1 (by decide) 0 (fixed 1) (orders 0) (order 0)
  have second := quadricPencilRulingDegree N L primitive θ (points 1) (points 0) roots (separate 1)
    1 0 (by decide) 0 (fixed 0) (orders 1) (order 1)
  have total := sum_le_sum (s := univ.erase (0 : Fin 5)) (fun m _ => combined m)
  rw [sum_add_distrib] at total
  have count : ∑ _ ∈ univ.erase (0 : Fin 5), (3 : ℕ) = 12 := by decide
  rw [count] at total
  omega

/-- A budget of one common order across the two lines of each coordinate
section gives the orders needed for the twelve-degree lower bound. -/
theorem quadricSplitPencilDegreeOfFixedOrders (N L : A) (primitive : IsRelPrime N L)
    (θ : Fin 5 → ℂ) (roots : Function.Injective θ) (points : Fin 2 → Fin 5 → ℂ)
    (separate : ∀ i, Function.Injective (points i)) (fixed : Fin 2 → Fin 5 → ℕ)
    (budget : ∀ m, fixed 0 m + fixed 1 m ≤ 1)
    (order : ∀ i m, (X i - C (points i m)) ^ (2-fixed i m) ∣ N - C (θ m) * L) :
    12 ≤ L.degreeOf 0 + L.degreeOf 1 := by
  refine quadricSplitPencilDegree N L primitive θ roots points separate (fun i m => 2-fixed i m) ?_ order ?_
  · intro i m
    have h := budget m
    fin_cases i
    · exact Nat.sub_pos_of_lt (show fixed 0 m < 2 by omega)
    · exact Nat.sub_pos_of_lt (show fixed 1 m < 2 by omega)
  · intro m
    have h := budget m
    omega

end
end SquareFreeQuintic
