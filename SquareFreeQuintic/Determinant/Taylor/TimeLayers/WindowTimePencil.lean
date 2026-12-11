/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowSpatialBoundary
import all SquareFreeQuintic.Determinant.Taylor.Relations.WindowSpatialBoundary
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! The time factors common to all monomials at a fixed Laurent exponent. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
open scoped Classical
noncomputable section

private abbrev Monomial (h : ℕ) := (Fin h ⊕ Fin h) →₀ ℕ

/-- The full cleared spatial exponent in the finite bidegree box. -/
def windowTimeExponent {h : ℕ} (l s : ℕ) (m : (Fin h ⊕ Fin h) →₀ ℕ) : ExponentBox h l s :=
  fun i => Fin.ofNat (l+2*s+1) (windowSpatialExponent m i)

/-- Each negative Laurent exponent forces a minimum exponent of the
corresponding right coordinate. -/
def windowTimePole {h l s : ℕ} (e : ExponentBox h l s) (i : Fin h) : ℕ :=
  s-(e i).val/2

private theorem spatialExponentData {h l s : ℕ} (m : Monomial h)
    (left : ∑ i, m (.inl i) = l) (right : ∑ i, m (.inr i) = s) (i : Fin h) :
    (windowTimeExponent l s m i).val = windowSpatialExponent m i ∧
    exponent (l := l) (s := s) (windowTimeExponent l s m) i = (m (.inl i) : ℤ)-2*m (.inr i) ∧
    windowTimePole (l := l) (s := s) (windowTimeExponent l s m) i ≤ m (.inr i) ∧
    2*(m (.inr i)-windowTimePole (l := l) (s := s) (windowTimeExponent l s m) i) ≤ m (.inl i) := by
  have upperL : m (.inl i) ≤ l := (single_le_sum (f := fun j => m (.inl j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq left
  have erase : (∑ j ∈ univ.erase i, m (.inr j)) + m (.inr i) = s :=
    (sum_erase_add univ (fun j => m (.inr j)) (mem_univ i)).trans right
  have upper : windowSpatialExponent m i < l+2*s+1 := by
    unfold windowSpatialExponent
    omega
  have eqn : (windowTimeExponent l s m i).val = windowSpatialExponent m i := by
    simp only [windowTimeExponent,Fin.val_ofNat,Nat.mod_eq_of_lt upper]
  refine ⟨eqn,?_,?_,?_⟩
  · rw [exponent,eqn,windowSpatialExponent]
    have er := congrArg (fun n : ℕ => (n : ℤ)) erase
    push_cast at er ⊢
    omega
  · rw [windowTimePole,eqn,windowSpatialExponent]
    omega
  · rw [windowTimePole,eqn,windowSpatialExponent]
    omega

/-- The time factor contributed by one right coordinate. -/
def windowTimeFactor (root : ℂ) : Polynomial ℂ :=
  1-Polynomial.C root*Polynomial.X

/-- The part of the time substitution forced by the Laurent exponents. -/
def windowTimePoleProduct {h l s : ℕ} (roots : Fin h → ℂ) (e : ExponentBox h l s) :
    Polynomial ℂ :=
  ∏ i, windowTimeFactor (roots i)^windowTimePole (l := l) (s := s) e i

/-- Collect monomials of the same Laurent exponent after removing their
common time factors. -/
def windowTimeQuotient {h l s : ℕ} (roots : Fin h → ℂ) (P : BiPoly h) (e : ExponentBox h l s) :
    Polynomial ℂ :=
  ∑ m ∈ P.support.filter (fun m => windowTimeExponent l s m = e),
    Polynomial.C (P.coeff m) * ∏ i, windowTimeFactor (roots i)^(m (.inr i)-windowTimePole (l := l) (s := s) e i)

private theorem windowTimeFactorDegree (root : ℂ) : (windowTimeFactor root).natDegree ≤ 1 := by
  unfold windowTimeFactor
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans (by simp)))

/-- At time order k a surviving quotient coefficient has the Laurent
support of a boundary form of bidegree (l−2k,s−k). -/
theorem windowTimeQuotientSupport {h l s k : ℕ} (roots : Fin h → ℂ) (P : BiPoly h)
    (degree : bidegree P l s) (e : ExponentBox h l s)
    (live : (windowTimeQuotient (l := l) (s := s) roots P e).coeff k ≠ 0) :
    k ≤ min (l/2) s ∧ exponent (l := l) (s := s) e ∈ laurentSupport h (l-2*k) (s-k) ∧
      (∑ i, exponent (l := l) (s := s) e i) = (l : ℤ)-2*s := by
  let p := windowTimePole (l := l) (s := s) e
  let U (m : Monomial h) := Polynomial.C (P.coeff m) *
    ∏ i, windowTimeFactor (roots i)^(m (.inr i)-p i)
  obtain ⟨m,supp,hc⟩ : ∃ m ∈ P.support.filter (fun m => windowTimeExponent l s m = e), (U m).coeff k ≠ 0 := by
    by_contra! vanishes
    exact live (by unfold windowTimeQuotient; rw [Polynomial.finsetSum_coeff]; exact sum_eq_zero vanishes)
  obtain ⟨hm,he⟩ := mem_filter.mp supp
  obtain ⟨left,right⟩ := degree m hm
  let f (i : Fin h) := m (.inr i)-p i
  let a (i : Fin h) := m (.inl i)-2*f i
  have entry (i : Fin h) := spatialExponentData m left right i
  have ple (i : Fin h) : p i ≤ m (.inr i) := by dsimp only [p]; rw [← he]; exact (entry i).2.2.1
  have fle (i : Fin h) : 2*f i ≤ m (.inl i) := by dsimp only [f,p]; rw [← he]; exact (entry i).2.2.2
  have kbound : k ≤ ∑ i, f i := by
    refine (Polynomial.le_natDegree_of_ne_zero hc).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
    exact (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum (fun i _ => by
      simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le (f i) (windowTimeFactorDegree (roots i))))
  have bsum : (∑ i, p i) + (∑ i, f i) = s := by
    rw [← sum_add_distrib,← right]
    exact sum_congr rfl fun i _ => by dsimp only [f]; have := ple i; omega
  have asum : (∑ i, a i) + 2*(∑ i, f i) = l := by
    rw [mul_sum,← sum_add_distrib,← left]
    exact sum_congr rfl fun i _ => by dsimp only [a]; have := fle i; omega
  have ν (i : Fin h) : exponent (l := l) (s := s) e i = (m (.inl i) : ℤ)-2*m (.inr i) :=
    he ▸ (entry i).2.1
  refine ⟨le_min (by omega) (by omega),⟨a,p,by omega,by omega,?_⟩,?_⟩
  · intro i
    rw [ν]
    dsimp only [a]
    rw [Nat.cast_sub (fle i),Nat.cast_mul]
    have sumAt : (f i : ℤ)+(p i : ℤ) = (m (.inr i) : ℤ) := by
      dsimp only [f]
      rw [Nat.cast_sub (ple i)]
      ring
    linear_combination 2*sumAt
  · have leftZ : (∑ i : Fin h, (m (.inl i) : ℤ)) = l := by exact_mod_cast left
    have rightZ : (∑ i : Fin h, (m (.inr i) : ℤ)) = s := by exact_mod_cast right
    simp_rw [ν]
    rw [sum_sub_distrib,← mul_sum,leftZ,rightZ]

private theorem collectedTimeProduct {h l s : ℕ} (roots : Fin h → ℂ) (P : BiPoly h)
    (degree : bidegree P l s) (e : ExponentBox h l s) :
    windowTimePoleProduct (l := l) (s := s) roots e * windowTimeQuotient (l := l) (s := s) roots P e =
      ∑ m ∈ P.support.filter (fun m => windowTimeExponent l s m = e),
        Polynomial.C (P.coeff m) * ∏ i, windowTimeFactor (roots i)^m (.inr i) := by
  rw [windowTimeQuotient,mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨member,he⟩ := mem_filter.mp hm
  obtain ⟨left,right⟩ := degree m member
  let p := windowTimePole (l := l) (s := s) e
  have factor (i : Fin h) : windowTimeFactor (roots i)^p i *
      windowTimeFactor (roots i)^(m (.inr i)-p i) = windowTimeFactor (roots i)^m (.inr i) := by
    rw [← pow_add]
    have le : p i ≤ m (.inr i) := by
      dsimp only [p]
      rw [← he]
      exact (spatialExponentData m left right i).2.2.1
    rw [show p i+(m (.inr i)-p i)=m (.inr i) by omega]
  rw [windowTimePoleProduct,mul_left_comm,← prod_mul_distrib]
  exact congrArg (Polynomial.C (P.coeff m) * ·) (prod_congr rfl (fun i _ => factor i))

/-- The quotient time factors expand to the actual original cleared
biform after the ordinary chart substitution. -/
theorem windowTimePencilExpansion {h l s : ℕ} {R : Type*} [CommRing R] (φ : ℂ →+* R)
    (roots : Fin h → ℂ) (P : BiPoly h) (degree : bidegree P l s) (U : Fin h → R) (t : R) :
    let Y := fun i => (1-φ (roots i)*t)*∏ j ∈ univ.erase i, (U j)^2
    eval₂Hom φ (Sum.elim U Y) P =
      ∑ e : ExponentBox h l s, ((windowTimePoleProduct (l := l) (s := s) roots e *
        windowTimeQuotient (l := l) (s := s) roots P e).eval₂ φ t) * ∏ i, U i^(e i).val := by
  intro Y
  let τ := Polynomial.eval₂RingHom φ t
  conv_lhs => rw [P.as_sum,map_sum]
  simp only [collectedTimeProduct roots P degree,show ∀ p, p.eval₂ φ t = τ p from fun p => rfl,
    map_sum,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_eq_single (windowTimeExponent l s m)]
  · obtain ⟨left,right⟩ := degree m hm
    simp only [ite_true,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Y,mul_pow,prod_mul_distrib,
      map_mul,map_prod,map_pow,map_sub,map_one,τ,windowTimeFactor,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,Polynomial.eval₂_X,(spatialExponentData m left right _).1]
    rw [mul_comm (∏ i, (1-φ (roots i)*t)^m (.inr i))]
    rw [← mul_assoc (∏ i, U i^m (.inl i)),boundaryProduct]
    ring
  · intro e _ h
    simp [Ne.symm h]
  · simp

/-- The index range for each time quotient follows from the residual
bidegree, including when the entire quotient is zero. -/
theorem windowTimeQuotientDegree {h l s : ℕ} (roots : Fin h → ℂ) (P : BiPoly h)
    (degree : bidegree P l s) (e : ExponentBox h l s) :
    (windowTimeQuotient (l := l) (s := s) roots P e).natDegree < min (l/2) s+1 := by
  let q := windowTimeQuotient (l := l) (s := s) roots P e
  by_cases vanishes : q = 0
  · simp [show windowTimeQuotient (l := l) (s := s) roots P e = 0 from vanishes]
  · exact Nat.lt_succ_of_le (windowTimeQuotientSupport roots P degree e
      (show q.coeff q.natDegree ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr vanishes)).1

end
end SquareFreeQuintic
