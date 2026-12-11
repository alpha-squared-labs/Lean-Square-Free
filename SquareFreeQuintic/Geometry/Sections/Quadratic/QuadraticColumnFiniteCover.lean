/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneMenuCover
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

/-- A monic time equation whose coefficients are functions of the left coordinates. -/
def monicTimeQuadratic {R : Type*} [CommRing R] (b c : R) : Polynomial R :=
  Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c

theorem monicTimeQuadratic_monic {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (monicTimeQuadratic b c).Monic := by
  have degree : (monicTimeQuadratic b c).natDegree = 2 := by
    simpa [monicTimeQuadratic] using Polynomial.natDegree_quadratic (b := b) (c := c) (one_ne_zero (α := R))
  rw [Polynomial.Monic, Polynomial.leadingCoeff, degree]
  simp [monicTimeQuadratic, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X]

private theorem optionEquivLeft_map_coefficients {R S τ : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (MvPolynomial.map f p) =
      Polynomial.map (MvPolynomial.map f) (optionEquivLeft R τ p) := by
  let lhs := (optionEquivLeft S τ).toRingHom.comp (MvPolynomial.map f)
  let rhs := (Polynomial.mapRingHom (MvPolynomial.map f)).comp (optionEquivLeft R τ).toRingHom
  have eqn : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [lhs, rhs]
    · rintro (_ | i) <;> simp [lhs, rhs]
  exact DFunLike.congr_fun eqn p

/-- With a bounded affine presentation, a finite collection of column lists
suffices wherever one list has independent remainders modulo the time equation.
Both the equation and all affine coordinate polynomials may vary. -/
theorem quadraticColumnFiniteCover {J I τ : Type*} [Finite J] [Finite τ]
    (bound : ℕ) (count : I → ℕ) (Q : (i : I) → Fin (count i) → MvPolynomial J ℂ) :
    ∃ S : Finset I, ∀ (f : (J × Bool ⊕ Bool) → restrictTotalDegree τ ℂ bound),
      let q := monicTimeQuadratic (f (.inr false)).val (f (.inr true)).val
      let u j := Polynomial.C (f (.inl (j,false))).val + Polynomial.X * Polynomial.C (f (.inl (j,true))).val
      (∃ i, LinearIndependent ℂ (fun j => (aeval u (Q i j)) %ₘ q)) →
      ∃ i ∈ S, LinearIndependent ℂ (fun j => (aeval u (Q i j)) %ₘ q) := by
  classical
  let L := J × Bool ⊕ Bool
  let σ := L × {m : τ →₀ ℕ // m.degree ≤ bound}
  let R := MvPolynomial σ ℂ
  let U := (boundedCoefficientEquiv τ R L bound).symm (fun t : σ => X t)
  let u (j : J) := Polynomial.C (U (.inl (j,false))).val +
    Polynomial.X * Polynomial.C (U (.inl (j,true))).val
  let q := monicTimeQuadratic (U (.inr false)).val (U (.inr true)).val
  let P (i) (j : Fin (count i)) := (optionEquivLeft R τ).symm
    ((aeval u (map (C : ℂ →+* R) (Q i j))) %ₘ q)
  obtain ⟨S,cover⟩ := polynomialColumnFiniteCover count P
  refine ⟨S,?_⟩
  intro f p v ind
  let x : σ → ℂ := boundedCoefficientEquiv τ ℂ L bound f
  let φ := MvPolynomial.map (eval x) (σ := τ)
  have spec (k) : φ (U k).val = (f k).val := by
    ext m
    rw [coeff_map]
    by_cases hm : m.degree ≤ bound
    · let s : {m : τ →₀ ℕ // m.degree ≤ bound} := ⟨m,hm⟩
      change eval x ((U k).val.coeff s.val) = (f k).val.coeff s.val
      simp [U,x]
    · rw [coeff_eq_zero_of_mem_restrictTotalDegree (U k).property (not_le.mp hm),
          coeff_eq_zero_of_mem_restrictTotalDegree (f k).property (not_le.mp hm),map_zero]
  have mapQuad : q.map φ = p := by
    simp [q,p,monicTimeQuadratic,spec,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have mapInput (j) : (u j).map φ = v j := by
    simp [u,v,spec,Polynomial.map_add,Polynomial.map_mul]
  have column (i) (j : Fin (count i)) :
      optionEquivLeft ℂ τ (map (eval x) (P i j)) = (aeval v (Q i j)) %ₘ p := by
    rw [optionEquivLeft_map_coefficients,show optionEquivLeft R τ (P i j) = _ from AlgEquiv.apply_symm_apply _ _]
    rw [Polynomial.map_modByMonic φ (monicTimeQuadratic_monic ..),mapQuad]
    congr 1
    let F := ((Polynomial.mapRingHom φ).comp (aeval u).toRingHom).comp (map (C : ℂ →+* R))
    have hF : F = (aeval v).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [F,φ,Polynomial.algebraMap_apply,algebraMap_eq]
        change eval x (C r) = r
        simp
      · intro k
        simpa [F] using mapInput k
    exact DFunLike.congr_fun hF (Q i j)
  have rank (i) : LinearIndependent ℂ (fun j => map (eval x) (P i j)) ↔
      LinearIndependent ℂ (fun j => (aeval v (Q i j)) %ₘ p) := by
    simp_rw [← column i]
    let e := (optionEquivLeft ℂ τ).toLinearEquiv
    exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).symm
  obtain ⟨i,hi⟩ := ind
  obtain ⟨k,hk,indep⟩ := cover x ⟨i,(rank i).mpr hi⟩
  exact ⟨k,hk,(rank k).mp indep⟩

end
end SquareFreeQuintic
