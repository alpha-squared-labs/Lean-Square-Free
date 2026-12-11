/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneProjectiveBezout
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Binary restrictions to the five coordinate lines. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {k : Type*} [Field k] [IsAlgClosed k]

private theorem lineRestriction {a : MvPolynomial (Fin 3) k} (linear : a.IsHomogeneous 1)
    (prime : Prime a) :
    ∃ (φ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k) (lift : (Fin 2 → k) → Fin 3 → k),
      (∀ P, φ P=0 ↔ a∣P) ∧ (∀ P, (φ P).totalDegree≤P.totalDegree) ∧
      (∀ x, x≠0 → lift x≠0) ∧ (∀ x P, eval x (φ P)=eval (lift x) P) := by
  classical
  change a ∈ homogeneousSubmodule _ k 1 at linear
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at linear
  obtain ⟨c,hc⟩ := linear
  obtain ⟨t,ct⟩ : ∃ t,c t≠0 := by
    by_contra! zero
    exact prime.ne_zero (by simpa [zero] using hc.symm)
  let b (j : Fin 2) := -c (t.succAbove j)/c t
  let coord : Fin 3 → MvPolynomial (Fin 2) k :=
    t.insertNth (∑ j, C (b j)*X j) X
  let φ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k := aeval coord
  let lift (x : Fin 2 → k) : Fin 3 → k := t.insertNth (∑ j,b j*x j) x
  have ev (x : Fin 2 → k) (P) : eval x (φ P)=eval (lift x) P := by
    change eval x (aeval coord P)=_
    rw [← aeval_eq_eval,← AlgHom.comp_apply]
    have comp : (aeval x).comp (aeval coord)=aeval (lift x) := by
      apply MvPolynomial.algHom_ext
      intro j
      induction j using t.succAboveCases <;> simp [coord,lift]
    rw [comp,aeval_eq_eval]
  have eqn (z : Fin 3 → k) : eval z a=c t*z t+∑ j,c (t.succAbove j)*z (t.succAbove j) := by
    rw [← hc]
    rw [Fin.sum_univ_succAbove _ t]
    simp [smul_eq_C_mul]
  have param (z : Fin 3 → k) : eval z a=0 → lift (fun j => z (t.succAbove j))=z := by
    intro zero
    rw [eqn] at zero
    funext j
    induction j using t.succAboveCases
    · simp only [lift,Fin.insertNth_apply_same,b]
      apply (mul_left_cancel₀ ct)
      rw [mul_sum]
      simp_rw [show ∀ j : Fin 2, c t*(-c (t.succAbove j)/c t*z (t.succAbove j)) =
        -(c (t.succAbove j)*z (t.succAbove j)) by intro j; field_simp]
      rw [sum_neg_distrib]; linear_combination -zero
    · simp [lift]
  have vanish : φ a=0 := by
    rw [←hc]
    simp only [smul_eq_C_mul,map_sum,map_mul,algHom_C,φ,aeval_X]
    rw [Fin.sum_univ_succAbove _ t]
    simp only [coord,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_sum]
    change (∑ j, C (c t)*(C (b j)*X j))+(∑ j,C (c (t.succAbove j))*X j)=0
    simp_rw [← mul_assoc,← C_mul,show ∀ j : Fin 2, c t * b j = -c (t.succAbove j) by intro j; dsimp [b]; field_simp]
    simp [map_neg,neg_mul]
  refine ⟨φ,lift,?_,?_,?_,ev⟩
  · intro P
    constructor
    · intro zero
      let I : Ideal (MvPolynomial (Fin 3) k) := Ideal.span {a}
      have mem : P ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
        intro z hz
        have za := hz a (Ideal.subset_span (Set.mem_singleton a))
        change eval z P=0
        rw [← param z za,←ev,zero,map_zero]
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp mem
      exact prime.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hn)
    · rintro ⟨D,rfl⟩
      rw [map_mul,vanish,zero_mul]
  · intro P
    apply (totalDegree_aeval_le (D := 1) P ?_).trans (by simp)
    intro j _
    induction j using t.succAboveCases
    · simp only [coord,Fin.insertNth_apply_same]
      apply totalDegree_finsetSum_le
      exact fun i _ => (totalDegree_mul _ _).trans (by simp)
    · simp [coord]
  · intro x nz z
    apply nz
    funext j
    simpa [lift] using congrFun z (t.succAbove j)

/-- Restriction to each coordinate line has exactly the principal kernel.
The other four lines give pairwise coprime binary forms of degree one. -/
theorem planeFiveLineRestrictions (a : Fin 5 → MvPolynomial (Fin 3) k)
    (linear : ∀ i,(a i).IsHomogeneous 1) (prime : ∀ i,Prime (a i))
    (separate : Pairwise fun i j => ¬ a i ∣ a j)
    (position : ∀ z : Fin 3 → k, z ≠ 0 → ∃ i j : Fin 5, i<j ∧
      ∀ t, t≠i → t≠j → eval z (a t) ≠ 0) :
    ∃ φ : Fin 5 → MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k,
      ∀ i, (∀ P, φ i P=0 ↔ a i∣P) ∧ (∀ P, (φ i P).totalDegree≤P.totalDegree) ∧
        (∀ j, j≠i → (φ i (a j)).totalDegree=1) ∧
        ∀ j l, j≠i → l≠i → j≠l → IsRelPrime (φ i (a j)) (φ i (a l)) := by
  classical
  choose φ v ker bound nz ev using fun i => lineRestriction (linear i) (prime i)
  refine ⟨φ,fun i => ⟨ker i,bound i,?_,?_⟩⟩
  · intro j ji
    have at0 (h : Fin 5) : eval (0 : Fin 3 → k) (a h)=0 := by
      simpa using (linear h).eval_smul (0 : k) (0 : Fin 3 → k)
    have zeroJ : φ i (a j)≠0 := mt (ker i _).mp (separate ji.symm)
    have upper := (bound i (a j)).trans (linear j).totalDegree_le
    by_contra! diff
    have deg : (φ i (a j)).totalDegree=0 := by omega
    let s := (φ i (a j)).coeff 0
    have hs : φ i (a j)=C s := totalDegree_eq_zero_iff_eq_C.mp deg
    have recover := (ker i (a j-C s)).mp (by simp [hs])
    obtain ⟨q,hq⟩ := recover
    have z := congrArg (eval (0 : Fin 3 → k)) hq
    change eval 0 (a j-C s)=eval 0 (a i*q) at z
    rw [map_sub,map_mul,at0,at0,eval_C,zero_mul,zero_sub,neg_eq_zero] at z
    exact zeroJ (by simpa [z] using hs)
  · intro j l ji li jl
    apply planeBinaryRelPrimeOfCommonOrigin
    intro x xj xl
    by_contra xn
    obtain ⟨p,q,_,other⟩ := position (v i x) (nz i x xn)
    have only (s : Fin 5) (hit : eval (v i x) (a s)=0) : s=p ∨ s=q := by
      by_contra! h
      exact other s h.1 h.2 hit
    have hi := only i (by rw [←ev,(ker i _).2 dvd_rfl,map_zero])
    have hj := only j ((ev i x _).symm.trans xj)
    have hl := only l ((ev i x _).symm.trans xl)
    grind

end
end SquareFreeQuintic
