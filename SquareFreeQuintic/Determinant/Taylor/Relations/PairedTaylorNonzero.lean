/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.PairedTaylor
public import SquareFreeQuintic.Determinant.Columns.BranchFilteredSections
import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- A biform outside the incidence ideal is nonzero somewhere on the
normalized time chart, with all left coordinates and the pivot denominator
nonzero. This includes charts translated by any complex center. -/
theorem pairedAmbientOpenPoint {r A B : ℕ} (θ : Fin 5 → ℂ) (I : Fin (r+1) ↪ Fin 5)
    (j : Fin (r+1)) (distinct : θ (I j) ≠ θ (I 0)) (P : BiPoly (r+1))
    (degree : bidegree P A B) (outside : P ∉ ambientIdeal θ I) :
    ∃ (a b : Fin (r+1) → ℂ) (z : ℂ), a 0 = 1 ∧ (∀ i, a i ≠ 0) ∧ 1-θ (I 0)*z ≠ 0 ∧
      (∀ i, (1-θ (I 0)*z)*(a i)^2*b i = 1-θ (I i)*z) ∧ eval (Sum.elim a b) P ≠ 0 := by
  classical
  let J := ambientIdeal θ I
  let t := θ ∘ I
  let U := productCoordinate (h := r+1)
  let d := t j-t 0
  have dn : d ≠ 0 := sub_ne_zero.mpr distinct
  let H := C (t j)*U 0-C (t 0)*U j
  let O := (∏ i : Fin (r+1), (X (.inl i) : BiPoly (r+1)))*X (.inr 0)*H
  have prime : J.IsPrime := by
    rw [show J = _ from ambientIdeal_pivots θ I 0 j distinct]
    apply partialIncidencePrime <;> simp
  let ev := eval (fun _ : Fin (r+1) ⊕ Fin (r+1) => (1:ℂ))
  have sub : J ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨c,eqn,_,rfl⟩
    simpa [ev,productCoordinate,RingHom.mem_ker] using eqn
  have openSet : O ∉ J := by
    intro mem
    have vanish : ev O = 0 := sub mem
    exact dn (by simpa [ev,O,H,U,productCoordinate,d] using vanish)
  have witness : ∃ x ∈ zeroLocus ℂ J, eval x (O*P) ≠ 0 := by
    by_contra! zeros
    have bad : O*P ∈ vanishingIdeal ℂ (zeroLocus ℂ J) := fun x hx => by simpa only [aeval_eq_eval] using zeros x hx
    rw [vanishingIdeal_zeroLocus_eq_radical,prime.isRadical.radical] at bad
    exact (prime.mem_or_mem bad).elim openSet outside
  obtain ⟨x,hx,good⟩ := witness
  let a i := x (.inl i)
  let b i := x (.inr i)
  let u i := a i^2*b i
  let h := t j*u 0-t 0*u j
  let z := (u 0-u j)/h
  have ux i : eval x (U i) = u i := by simp [U,u,a,b,productCoordinate]
  rw [map_mul] at good
  have op : (∏ i, a i)*b 0*h ≠ 0 := by
    have := left_ne_zero_of_mul good
    simpa only [O,H,map_mul,map_sub,map_prod,eval_X,eval_C,ux] using this
  have hn := right_ne_zero_of_mul op
  have bn := right_ne_zero_of_mul (left_ne_zero_of_mul op)
  have an i := prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul op)) i (mem_univ _)
  have un : u 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ (an 0)) bn
  have interp (i : Fin (r+1)) : d*u i = (t j-t i)*u 0+(t i-t 0)*u j := by
    by_cases iz : i=0
    · subst i; simp [d]
    by_cases ij : i=j
    · subst i; simp [d]
    have mem : incidenceRelation t 0 j i ∈ J := by
      rw [show J = _ from ambientIdeal_pivots θ I 0 j distinct]
      exact Ideal.subset_span ⟨i,by simp [iz,ij],rfl⟩
    have eqn := hx _ mem
    simp only [aeval_eq_eval,incidenceRelation,map_sub,map_mul,eval_C,incidenceWeight] at eqn
    rw [ux i,ux 0,ux j] at eqn
    change u i - (1-(t i-t 0)/d)*u 0 - ((t i-t 0)/d)*u j = 0 at eqn
    field_simp [dn] at eqn
    dsimp [d] at eqn ⊢
    linear_combination eqn
  have iden (i : Fin (r+1)) : 1-t i*z = d*u i/h := by
    dsimp [z]
    field_simp [hn]
    dsimp only [h]
    linear_combination -(interp i)
  have denom : 1-t 0*z ≠ 0 := (iden 0) ▸ div_ne_zero (mul_ne_zero dn un) hn
  let a' i := (a 0)⁻¹*a i
  let b' i := (b 0)⁻¹*b i
  refine ⟨a',b',z,inv_mul_cancel₀ (an 0),fun i => mul_ne_zero (inv_ne_zero (an 0)) (an i),denom,?_,?_⟩
  · intro i
    change (1-t 0*z)*(a' i)^2*b' i = 1-t i*z
    rw [iden,iden]
    dsimp [a',b',u]
    field_simp [hn,an 0,bn]
  · rw [show eval (Sum.elim a' b') P = _ from scaleGridSection P A B degree a b (a 0)⁻¹ (b 0)⁻¹]
    have xy : Sum.elim a b = x := by funext i; cases i <;> rfl
    rw [xy]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (an 0))) (pow_ne_zero _ (inv_ne_zero bn))) (right_ne_zero_of_mul good)

/-- Any nonzero time scaling and any center preserve a genuine projected
relation as a nonzero cleared polynomial. Specializing a parameter family is
allowed before this test. -/
theorem pairedTaylorRelationNonzero {r A B : ℕ} {π : Type*} (θ : Fin 5 → ℂ) (I : Fin (r+1) ↪ Fin 5)
    (j : Fin (r+1)) (distinct : θ (I j) ≠ θ (I 0)) (center : Fin r → MvPolynomial π ℂ)
    (scale : MvPolynomial π ℂ) (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (p : π → ℂ) (nz : eval p scale ≠ 0) (degree : bidegree (map (eval p) P) A B)
    (outside : map (eval p) P ∉ ambientIdeal θ I) :
    map (eval p) (pairedTaylorPolynomial (θ ∘ I) center scale P) ≠ 0 := by
  obtain ⟨a,b,z,axis,an,den,inc,nonzero⟩ := pairedAmbientOpenPoint θ I j distinct _ degree outside
  let v : Option (Fin r) → ℂ := Option.elim' (z/eval p scale) (fun i => a i.succ-eval p (center i))
  have time : eval p scale*v none = z := mul_div_cancel₀ _ nz
  have iden := pairedTaylorEvaluation (θ ∘ I) center scale P p v a b A B degree axis
    (fun i => by simp [v]) (fun i => by rw [time]; exact inc i)
  rw [time] at iden
  intro zero
  rw [zero,map_zero] at iden
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero den (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (an i))))) nonzero) iden.symm

end
end SquareFreeQuintic
