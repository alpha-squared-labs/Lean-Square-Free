/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Local conditions from the two base ideals of the diagonal parameter surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
open scoped Pointwise
noncomputable section

private theorem spanPairPower {R : Type*} [CommRing R] (x y : R) (l : ℕ) :
    (Ideal.span {x,y})^l = Ideal.span (Set.range fun i : Fin (l+1) => x^i.val*y^(l-i)) := by
  classical
  induction l with
  | zero => simp [Ideal.one_eq_top]
  | succ l ih =>
    rw [Submodule.pow_succ,ih,Ideal.span_mul_span]
    apply congrArg Ideal.span
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,v,hv,rfl⟩
      rcases hv with rfl | hv
      · refine ⟨⟨i+1,by omega⟩,?_⟩
        simp only [Nat.succ_sub_succ_eq_sub,pow_succ]
        ring
      · obtain rfl := Set.mem_singleton_iff.mp hv
        refine ⟨⟨i,by omega⟩,?_⟩
        dsimp only
        rw [show l+1-i.val = (l-i)+1 by omega,pow_succ]
        ring
    · rintro ⟨i,rfl⟩
      by_cases pos : i.val = 0
      · refine ⟨_,⟨0,rfl⟩,y,Set.mem_insert_of_mem _ rfl,?_⟩
        simp [pos,pow_succ]
      · let j : Fin (l+1) := ⟨i.val-1,by omega⟩
        refine ⟨_,⟨j,rfl⟩,x,Set.mem_insert _ _,?_⟩
        have h : i.val = j.val+1 := by dsimp [j]; omega
        dsimp only
        rw [h,pow_succ,Nat.succ_sub_succ_eq_sub]; ring

/-- In bidegree (l,s) the local ideal is (x,y)^l (x,y²)^s.
The smallest ideal generator at fixed x-exponent i has y-exponent
(l+s−i)₊+(s−i)₊. All monomials below it survive in the quotient. -/
def diagonalBaseThreshold (l s i : ℕ) := (l+s-i)+(s-i)

private theorem baseExponents (l s i j : ℕ) :
    (∃ r ≤ l, ∃ t ≤ s, r+t ≤ i ∧ (l-r)+2*(s-t) ≤ j) ↔ diagonalBaseThreshold l s i ≤ j := by
  unfold diagonalBaseThreshold
  constructor
  · rintro ⟨r,hr,t,ht,hi,hj⟩
    omega
  · intro h
    exact ⟨min l (i-s),by omega,min i s,by omega,by omega,by omega⟩

/-- The product of the two base ideals imposes exactly the stated staircase
of Taylor coefficient conditions in the two regular parameters. -/
theorem diagonalBaseIdealMembership {k : Type*} [Field k] (l s : ℕ) (p : MvPolynomial (Fin 2) k) :
    let x := (X 0 : MvPolynomial (Fin 2) k)
    let y := (X 1 : MvPolynomial (Fin 2) k)
    p ∈ (Ideal.span {x,y})^l*(Ideal.span {x,y^2})^s ↔
      ∀ d ∈ p.support, diagonalBaseThreshold l s (d 0) ≤ d 1 := by
  classical
  intro x y
  let exp (i j : ℕ) := Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j
  let S : Set (Fin 2 →₀ ℕ) := Set.range fun t : Fin (l+1) × Fin (s+1) =>
    exp (t.1.val+t.2.val) ((l-t.1.val)+2*(s-t.2.val))
  have mon (i j : ℕ) : x^i*y^j = MvPolynomial.monomial (exp i j) (1:k) := by
    simp only [x,y,X_pow_eq_monomial,MvPolynomial.monomial_mul_monomial,one_mul,exp]
  have gens :
      (Set.range (fun i : Fin (l+1) => x^i.val*y^(l-i))) *
        (Set.range (fun j : Fin (s+1) => x^j.val*(y^2)^(s-j))) =
          (fun d => MvPolynomial.monomial d (1:k)) '' S := by
    have eqn (i : Fin (l+1)) (j : Fin (s+1)) :
        (x^i.val*y^(l-i))*(x^j.val*(y^2)^(s-j)) =
        MvPolynomial.monomial (exp (i.val+j.val) ((l-i)+2*(s-j))) 1 := by
      rw [← mon,pow_add,pow_add,pow_mul]; ring
    ext t
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨_,⟨(i,j),rfl⟩,(eqn i j).symm⟩
    · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,eqn i j⟩
  rw [spanPairPower,spanPairPower,Ideal.span_mul_span,gens,mem_ideal_span_monomial_image]
  apply forall_congr' fun d => forall_congr' fun _ => ?_
  rw [← baseExponents]
  constructor
  · rintro ⟨_,⟨⟨i,j⟩,rfl⟩,le⟩
    exact ⟨i,by omega,j,by omega,by simpa [exp] using le 0,by simpa [exp] using le 1⟩
  · rintro ⟨r,hr,t,ht,h₁,h₂⟩
    refine ⟨_,⟨(⟨r,by omega⟩,⟨t,by omega⟩),rfl⟩,?_⟩
    intro i
    fin_cases i <;> simpa [exp] using (by first | exact h₁ | exact h₂ : _)

/-- Twice the local number of independent coefficient conditions, including
the contribution from the infinitely near point. -/
theorem diagonalBaseConditionCount (l s : ℕ) :
    2*(∑ i ∈ Finset.range (l+s), diagonalBaseThreshold l s i) =
      (l+s)*(l+s+1)+s*(s+1) := by
  have tri (n : ℕ) : 2*(∑ i ∈ Finset.range n, (n-i)) = n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      rw [Nat.mul_add,ih]; ring
  have short : (∑ i ∈ Finset.range (l+s), (s-i)) = ∑ i ∈ Finset.range s, (s-i) := by
    apply (Finset.sum_subset (Finset.range_mono (by omega : s ≤ l+s)) ?_).symm
    intro i _ hi
    simp only [Finset.mem_range] at hi
    omega
  simp only [diagonalBaseThreshold,Finset.sum_add_distrib,short]
  rw [Nat.mul_add,tri,tri]

/-- The local quotient really has one independent coefficient for each
surviving monomial, including for l = 0 or s = 0. -/
theorem diagonalBaseColength (k : Type*) [Field k] (l s : ℕ) :
    let R := MvPolynomial (Fin 2) k
    let x := (X 0 : R)
    let y := (X 1 : R)
    let I := (Ideal.span {x,y})^l*(Ideal.span {x,y^2})^s
    2 * Module.finrank k (R ⧸ I) = (l+s)*(l+s+1)+s*(s+1) := by
  classical
  intro R x y I
  let J := (i : Fin (l+s)) × Fin (diagonalBaseThreshold l s i)
  let exp (t : J) : Fin 2 →₀ ℕ := Finsupp.single 0 t.1.val + Finsupp.single 1 t.2.val
  have e₀ (t : J) : exp t 0 = t.1.val := by simp [exp]
  have e₁ (t : J) : exp t 1 = t.2.val := by simp [exp]
  have ei : Function.Injective exp := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h
    have fst : i = a := Fin.ext (by simpa only [e₀] using DFunLike.congr_fun h 0)
    subst a
    have snd : j = b := Fin.ext (by simpa only [e₁] using DFunLike.congr_fun h 1)
    subst b; rfl
  let f : R →ₗ[k] (J → k) := LinearMap.pi fun t => MvPolynomial.lcoeff k (exp t)
  have surj (w : J → k) : ∃ p, f p = w := by
    refine ⟨∑ t, monomial (exp t) (w t),funext fun t => ?_⟩
    change (∑ z, monomial (exp z) (w z)).coeff (exp t) = w t
    simp [coeff_monomial,ei.eq_iff]
  have ker : I.restrictScalars k = LinearMap.ker f := by
    ext p
    change p ∈ I ↔ f p = 0
    rw [show (p ∈ I) ↔ _ from diagonalBaseIdealMembership l s p]
    constructor
    · intro h
      funext t
      change p.coeff (exp t) = 0
      by_contra nonzero
      have H := h _ (mem_support_iff.mpr nonzero)
      rw [e₀,e₁] at H
      exact (Nat.not_le_of_lt t.2.isLt) H
    · intro van d live
      by_contra! small
      have bound : d 0 < l+s := by unfold diagonalBaseThreshold at small; omega
      let t : J := ⟨⟨d 0,bound⟩,⟨d 1,small⟩⟩
      have form : exp t = d := by
        ext i
        fin_cases i
        · exact e₀ t
        · exact e₁ t
      have coeff := congrFun van t
      change p.coeff (exp t) = 0 at coeff
      exact (mem_support_iff.mp live) (form ▸ coeff)
  let iso := (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective surj)
  have dim : Module.finrank k (R ⧸ I) = Fintype.card J := by
    calc
      _ = Module.finrank k (J → k) := iso.finrank_eq
      _ = _ := Module.finrank_fintype_fun_eq_card ..
  have num : Fintype.card J = ∑ i ∈ Finset.range (l+s), diagonalBaseThreshold l s i := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range _ _
  rw [dim,num]
  exact diagonalBaseConditionCount l s

/-- The dimension of the ambient bidegree rectangle, less the five
local quotient lengths. This count is independent of any global statement
about multiplication of the two linear systems. -/
theorem diagonalBaseDimensionBalance (k : Type*) [Field k] (l s : ℕ) :
    let R := MvPolynomial (Fin 2) k
    let x := (X 0 : R)
    let y := (X 1 : R)
    let I := (Ideal.span {x,y})^l*(Ideal.span {x,y^2})^s
    2*((l+4*s+1)*(4*l+2*s+1)) =
      10*Module.finrank k (R ⧸ I) + (3*l^2+26*l*s+6*s^2+5*l+2*s+2) := by
  intro R x y I
  have h := diagonalBaseColength k l s
  change 2*Module.finrank k (R ⧸ I) = _ at h
  nlinarith only [h]

end
end SquareFreeQuintic
