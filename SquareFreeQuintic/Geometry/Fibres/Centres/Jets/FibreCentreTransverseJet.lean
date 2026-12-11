/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSpecialization
import TauCeti.LinearAlgebra.Exact
import Mathlib.Tactic

/-! A transverse point section inherits at least the
generic normal multiplicity along a coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter
open scoped Topology
noncomputable section

private theorem nilpotentRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : Module.End K V) (n : ℕ) (zero : f^n=0) :
    Module.finrank K V ≤ n * Module.finrank K f.ker := by
  have bound (j : ℕ) : Module.finrank K (f^j).ker ≤ j * Module.finrank K f.ker := by
    induction j with
    | zero => simp [Module.End.one_eq_id]
    | succ j ih =>
      rw [pow_succ,Module.End.mul_eq_comp,LinearMap.finrank_ker_comp_eq_finrank_ker_add]
      have small := (f.kerCompToKer (f^j)).range.finrank_le
      rw [Nat.succ_mul]
      omega
  have h := bound n
  rw [zero,LinearMap.ker_zero,finrank_top] at h
  exact h

/-- On a truncated normal fibre, imposing one equation through the origin
costs a factor at most the truncation exponent in vector-space dimension. -/
theorem fibreCentreTransverseJetBound {K : Type*} [Field K] {r : ℕ} (I : Ideal (MvPolynomial (Fin r) K))
    (L : MvPolynomial (Fin r) K) (through : L∈fibreCentreOrigin r K) (n : ℕ) :
    let J := I ⊔ fibreCentreOrigin r K^n
    Module.finrank K (MvPolynomial (Fin r) K ⧸ J) ≤
      n * Module.finrank K (MvPolynomial (Fin r) K ⧸ (J ⊔ Ideal.span {L})) := by
  intro J
  let A := MvPolynomial (Fin r) K ⧸ J
  let : Module.Finite K A := fibreCentreFiniteJet I n
  let f := Algebra.lmul K A (Ideal.Quotient.mk J L)
  let H := J ⊔ Ideal.span {L}
  let q := (Ideal.Quotient.factorₐ K (show J≤H from le_sup_left)).toLinearMap
  have onto : Function.Surjective q := Ideal.Quotient.factor_surjective (show J≤H from le_sup_left)
  have nilp : f^n=0 := by
    rw [show f=Algebra.lmul K A (Ideal.Quotient.mk J L) from rfl,←map_pow,←map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.pow_mem_pow through n)),map_zero]
  have same : q.ker = f.range := by
    ext z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk H p=0 ↔ ∃ t : A, Ideal.Quotient.mk J L*t=Ideal.Quotient.mk J p
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro belongs
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp belongs
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨Ideal.Quotient.mk J c,by rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,map_mul]⟩
    · rintro ⟨t,ht⟩
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective t
      have rel : p-L*c∈J := Ideal.Quotient.eq.mp (by rw [map_mul]; exact ht.symm)
      exact Submodule.mem_sup.mpr ⟨_,rel,_,Ideal.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel ..⟩
  have dims := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,same] at dims
  have eqn := f.finrank_range_add_finrank_ker
  change _ + Module.finrank K f.range = Module.finrank K A at dims
  have rank : Module.finrank K f.ker = Module.finrank K (MvPolynomial (Fin r) K ⧸ H) := by omega
  exact rank ▸ nilpotentRank f n nilp

/-- If the generic normal jets eventually have normalized dimension greater
than `m-1`, then in every
specialized parameter fibre the truncated proper point slice eventually
has at least `m` dimensions. The slicing equation can depend on the chosen
special fibre and need only pass through the chosen point. -/
theorem fibreCentreSpecializedSliceLower {R F K : Type*} [CommRing R] [Field F] [Field K]
    [IsDomain R] [IsPrincipalIdealRing R] [Algebra R F] [IsFractionRing R F] [Algebra R K]
    {r : ℕ} (I : Ideal (MvPolynomial (Fin r) R)) (L : MvPolynomial (Fin r) K) (through : L∈fibreCentreOrigin r K)
    (m : ℕ) (near : ∀ᶠ n : ℕ in atTop, (m:ℝ)-1 <
      (Module.finrank F (MvPolynomial (Fin r) F ⧸ (I.map (MvPolynomial.map (algebraMap R F)) ⊔ fibreCentreOrigin r F^n)):ℝ)/(n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, m ≤ Module.finrank K (MvPolynomial (Fin r) K ⧸
      ((I.map (MvPolynomial.map (algebraMap R K)) ⊔ fibreCentreOrigin r K^n) ⊔ Ideal.span {L})) := by
  filter_upwards [near,eventually_gt_atTop (0:ℕ)] with n close pos
  let dim := Module.finrank K (MvPolynomial (Fin r) K ⧸
      ((I.map (MvPolynomial.map (algebraMap R K)) ⊔ fibreCentreOrigin r K^n) ⊔ Ideal.span {L}))
  have upper := (fibreCentreSpecializedJet (F := F) (K := K) I n).trans
    (fibreCentreTransverseJetBound (I.map (MvPolynomial.map (algebraMap R K))) L through n)
  have realUpper : ((Module.finrank F (MvPolynomial (Fin r) F ⧸
      (I.map (MvPolynomial.map (algebraMap R F)) ⊔ fibreCentreOrigin r F^n))):ℝ)/(n:ℝ) ≤ dim := by
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<n)).mpr
    rw [mul_comm]
    exact_mod_cast upper
  have lt : (m:ℝ) < dim+1 := by linarith only [lt_of_lt_of_le close realUpper]
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

end
end SquareFreeQuintic
