/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! Degree control for the two plane equations, in an affine chart
where their highest homogeneous parts have no common factor. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

variable {k σ : Type*} [Field k]
private abbrev P (σ k : Type*) [Field k] := MvPolynomial σ k

private theorem lowerDegree {p : P σ k} {n : ℕ} (bound : p.totalDegree ≤ n+1)
    (van : homogeneousComponent (n+1) p = 0) : p.totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro m hm
  have le := (le_totalDegree hm).trans bound
  have ne : m.degree ≠ n+1 := by
    intro eqn
    have h := congrArg (fun p : P σ k => p.coeff m) van
    simp [coeff_homogeneousComponent,eqn,mem_support_iff.mp hm] at h
  change m.degree ≤ n
  change m.degree ≤ n+1 at le
  omega

private theorem headProduct {p q : P σ k} {d e : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    homogeneousComponent (d+e) (p*q) = homogeneousComponent d p * homogeneousComponent e q := by
  classical
  have homogeneous := (homogeneousComponent_isHomogeneous d p).mul
    (homogeneousComponent_isHomogeneous e q)
  rw [← homogeneousComponent_eq_self homogeneous]
  ext m
  simp only [coeff_homogeneousComponent]
  split_ifs with deg
  · rw [coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    have sum := Finset.mem_antidiagonal.mp hab
    have total : a.degree + b.degree = d+e := by rw [← map_add,sum,deg]
    simp only [coeff_homogeneousComponent]
    by_cases ha : p.coeff a = 0
    · simp [ha]
    by_cases hb : q.coeff b = 0
    · simp [hb]
    have ba : a.degree ≤ d := (le_totalDegree (mem_support_iff.mpr ha)).trans hp
    have bb : b.degree ≤ e := (le_totalDegree (mem_support_iff.mpr hb)).trans hq
    simp [show a.degree = d by omega,show b.degree = e by omega]
  · rfl

/-- A homogeneous nonzero factor of a homogeneous product leaves a
homogeneous quotient of the complementary degree. -/
theorem planeHomogeneousQuotient {f q : MvPolynomial σ k} {d g : ℕ} (nz : f ≠ 0)
    (factor : f.IsHomogeneous d) (product : (f*q).IsHomogeneous g) : q.IsHomogeneous (g-d) := by
  by_cases z : q = 0
  · subst q; exact isHomogeneous_zero σ k (g-d)
  have eqn := product.totalDegree (mul_ne_zero nz z)
  rw [totalDegree_mul_of_isDomain nz z,factor.totalDegree nz] at eqn
  have h := headProduct factor.totalDegree_le (le_refl q.totalDegree)
  rw [eqn,homogeneousComponent_eq_self product,homogeneousComponent_eq_self factor] at h
  have id := mul_left_cancel₀ nz h
  rw [show g-d = q.totalDegree by omega]
  exact (congrArg (fun P : MvPolynomial σ k => P.IsHomogeneous q.totalDegree) id).mpr
    (homogeneousComponent_isHomogeneous _ _)

private theorem boundedPairStep {f g a b : P σ k} {d e r : ℕ}
    (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ e)
    (hf : homogeneousComponent d f ≠ 0)
    (rel : IsRelPrime (homogeneousComponent d f) (homogeneousComponent e g))
    (da : a.totalDegree ≤ r+e+1) (db : b.totalDegree ≤ r+d+1)
    (dh : (a*f+b*g).totalDegree ≤ r+d+e) :
    ∃ a' b' : P σ k, a'.totalDegree ≤ r+e ∧ b'.totalDegree ≤ r+d ∧
      a'*f+b'*g = a*f+b*g := by
  let F := homogeneousComponent d f
  let G := homogeneousComponent e g
  let A := homogeneousComponent (r+e+1) a
  let B := homogeneousComponent (r+d+1) b
  have eqn : A*F+B*G = 0 := by
    have h := homogeneousComponent_eq_zero (r+d+e+1) (a*f+b*g) (by omega)
    rw [map_add,show r+d+e+1 = (r+e+1)+d by omega,headProduct da df,
      show (r+e+1)+d = (r+d+1)+e by omega,headProduct db dg] at h
    exact h
  have dvd : F ∣ G*B := ⟨-A,by linear_combination eqn⟩
  obtain ⟨c,hc⟩ := rel.dvd_of_dvd_mul_left dvd
  have dc : c.totalDegree ≤ r+1 := by
    by_cases zero : c = 0
    · simp [zero]
    have le := (homogeneousComponent_isHomogeneous (r+d+1) b).totalDegree_le
    change B.totalDegree ≤ _ at le
    rw [hc,totalDegree_mul_of_isDomain hf zero,
      (homogeneousComponent_isHomogeneous d f).totalDegree hf] at le
    omega
  let C := homogeneousComponent (r+1) c
  have proj : B = F*C := by
    have h := congrArg (homogeneousComponent (d+(r+1))) hc
    rw [show d+(r+1) = r+d+1 by omega,
      homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ b),
      show r+d+1 = d+(r+1) by omega,
      headProduct (homogeneousComponent_isHomogeneous d f).totalDegree_le dc,
      homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d f)] at h
    simpa only [B,F,C,show d+(r+1) = r+d+1 by omega] using h
  have ac : A = -C*G := by
    apply mul_right_cancel₀ hf
    change A*F = (-C*G)*F
    rw [proj] at eqn
    linear_combination eqn
  refine ⟨a+c*g,b-c*f,?_,?_,by ring⟩
  · apply lowerDegree ((totalDegree_add _ _).trans (max_le da ((totalDegree_mul _ _).trans
        (by omega))))
    rw [map_add,show r+e+1 = (r+1)+e by omega,headProduct dc dg]
    rw [show r+1+e = r+e+1 by omega]
    change A + C*G = 0
    rw [ac]; ring
  · apply lowerDegree ((totalDegree_sub _ _).trans (max_le db ((totalDegree_mul _ _).trans
        (by omega))))
    rw [map_sub,show r+d+1 = (r+1)+d by omega,headProduct dc df]
    rw [show r+1+d = r+d+1 by omega]
    change B - C*F = 0
    rw [proj]; ring

theorem planeTopFormNeZero {f : MvPolynomial σ k} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  cases eqn : f.totalDegree with
  | zero =>
    rw [homogeneousComponent_zero,← totalDegree_eq_zero_iff_eq_C.mp eqn]
    exact hf
  | succ n =>
    intro van
    have := lowerDegree (n := n) (by omega : f.totalDegree ≤ _) van
    omega

/-- Coprimality at infinity implies coprimality in the affine plane. -/
theorem planeRelPrimeOfTopForms {f g : MvPolynomial σ k} (hf : f ≠ 0)
    (rel : IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)) :
    IsRelPrime f g := by
  rintro q ⟨a,fa⟩ ⟨b,gb⟩
  have qn : q ≠ 0 := by rintro rfl; simp_all
  have divides (w : P σ k) : homogeneousComponent q.totalDegree q ∣
      homogeneousComponent (q*w).totalDegree (q*w) := by
    by_cases wn : w = 0
    · simp [wn]
    rw [totalDegree_mul_of_isDomain qn wn,headProduct le_rfl le_rfl]
    exact dvd_mul_right _ _
  have unit := rel (fa ▸ divides a) (gb ▸ divides b)
  have zero := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp unit).2
  have deg : q.totalDegree = 0 :=
    ((homogeneousComponent_isHomogeneous _ q).totalDegree (planeTopFormNeZero qn)).symm.trans zero
  rw [totalDegree_eq_zero_iff_eq_C.mp deg]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro zero
  exact qn (by rw [totalDegree_eq_zero_iff_eq_C.mp deg,zero]; simp)

/-- Every element of the plane intersection ideal of degree at most
r+d+e has a representation respecting the two degree shifts, provided
the top forms of degrees d and e have no common factor. -/
theorem planeBoundedPairRepresentation {f g h : MvPolynomial σ k} {d e : ℕ} (r : ℕ)
    (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ e)
    (hf : homogeneousComponent d f ≠ 0)
    (rel : IsRelPrime (homogeneousComponent d f) (homogeneousComponent e g))
    (dh : h.totalDegree ≤ r+d+e) (mem : h ∈ Ideal.span ({f,g} : Set (MvPolynomial σ k))) :
    ∃ a b : MvPolynomial σ k, a.totalDegree ≤ r+e ∧ b.totalDegree ≤ r+d ∧ a*f+b*g = h := by
  obtain ⟨a,b,rep⟩ := Ideal.mem_span_pair.mp mem
  suffices descend : ∀ t : ℕ, ∀ a b : P σ k, a.totalDegree ≤ r+t+e → b.totalDegree ≤ r+t+d →
      a*f+b*g = h → ∃ a b : P σ k, a.totalDegree ≤ r+e ∧ b.totalDegree ≤ r+d ∧ a*f+b*g = h by
    exact descend (a.totalDegree+b.totalDegree) a b (by omega) (by omega) rep
  intro t
  induction t with
  | zero => exact fun a b ha hb rep => ⟨a,b,ha,hb,rep⟩
  | succ t ih =>
    intro a b ha hb rep
    obtain ⟨a',b',da,db,eqn⟩ := boundedPairStep (r := r+t) df dg hf rel (by omega : a.totalDegree ≤ _)
      (by omega : b.totalDegree ≤ _) (by rw [rep]; omega)
    exact ih a' b' da db (eqn.trans rep)

end
end SquareFreeQuintic
