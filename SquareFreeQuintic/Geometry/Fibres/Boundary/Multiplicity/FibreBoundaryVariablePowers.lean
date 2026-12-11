/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupport
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.Polynomial.Quotient

/-! Adding an independent support parameter to the boundary parameter ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

private def coefficientIdeal {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) : Ideal R[X] where
  carrier := {f | ∀ k, f.coeff k ∈ I^(n-k)}
  zero_mem' := by intro k; simp
  add_mem' := by intro f g hf hg k; simp only [coeff_add]; exact (I^_).add_mem (hf k) (hg k)
  smul_mem' := by
    intro f g hg k
    rw [smul_eq_mul,coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨i,j⟩ hij
    have total : i+j = k := by simpa using hij
    exact (I^_).mul_mem_left _ (Ideal.pow_le_pow_right (by omega : n-k ≤ n-j) (hg j))

private theorem coefficientIdealMul {R : Type} [CommRing R] (I : Ideal R) (a b : ℕ) :
    coefficientIdeal I a * coefficientIdeal I b ≤ coefficientIdeal I (a+b) := by
  apply Ideal.mul_le.mpr
  intro f hf g hg k
  rw [coeff_mul]
  apply Ideal.sum_mem
  rintro ⟨i,j⟩ hij
  have total : i+j = k := by simpa using hij
  have prod := Ideal.mul_mem_mul (hf i) (hg j)
  rw [←pow_add] at prod
  exact Ideal.pow_le_pow_right (by omega : a+b-k ≤ (a-i)+(b-j)) prod

/-- Powers of the full ideal formed by a base parameter ideal and a new
independent variable, in coefficients including every infinitesimal layer. -/
theorem fibreBoundaryVariableParameterPowers {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) (f : R[X]) :
    let J := I.map C ⊔ Ideal.span {X}
    f ∈ J^n ↔ ∀ k, f.coeff k ∈ I^(n-k) := by
  intro J
  have base : J ≤ coefficientIdeal I 1 := by
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha k
      cases k with
      | zero => simpa using ha
      | succ k => simp
    · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      intro k
      cases k <;> simp
  have filter (m : ℕ) : J^m ≤ coefficientIdeal I m := by
    induction m with
    | zero => intro g _ k; simp
    | succ m ih => rw [pow_succ]; exact (mul_le_mul' ih base).trans (coefficientIdealMul I m 1)
  refine ⟨fun hf => filter n hf,fun hf => ?_⟩
  have x : X ∈ J := (show Ideal.span {X} ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_singleton X))
  have c (k : ℕ) : C (f.coeff k) ∈ J^(n-k) := by
    have h := Ideal.mem_map_of_mem (C : R →+* R[X]) (hf k)
    rw [Ideal.map_pow] at h
    exact (pow_le_pow_left' (show I.map C ≤ J from le_sup_left) (n-k)) h
  rw [←sum_C_mul_X_pow_eq f]
  apply Ideal.sum_mem
  intro k _
  have term := Ideal.mul_mem_mul (c k) (Ideal.pow_mem_pow x k)
  rw [←pow_add] at term
  exact Ideal.pow_le_pow_right (by omega : n ≤ n-k+k) term

/-- Before localization, the length over the base of the n-th full
parameter quotient is the sum of the lengths of the first n powers of
the base ideal. This holds without a Cohen–Macaulay hypothesis. -/
theorem fibreBoundaryVariableLengthSum {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) :
    let J := I.map (C : R →+* R[X]) ⊔ Ideal.span {X}
    Module.length R (R[X] ⧸ J^n) = ∑ k : Fin n, Module.length R (R ⧸ I^(n-k.val)) := by
  classical
  intro J
  let U := (J^n).restrictScalars R
  let M (k : Fin n) := R ⧸ I^(n-k.val)
  let g : R[X] →ₗ[R] ((k : Fin n) → M k) := LinearMap.pi (fun k => (I^(n-k.val)).mkQ.comp (lcoeff R k.val))
  have component (f : R[X]) (k : Fin n) : g f k = Ideal.Quotient.mk (I^(n-k.val)) (f.coeff k.val) := rfl
  have onto : Function.Surjective g := by
    intro b
    choose a ha using fun k => (Ideal.Quotient.mk_surjective (b k))
    refine ⟨ofFn n a,funext fun k => ?_⟩
    rw [component,ofFn_coeff_eq_val_of_lt a k.isLt]
    exact ha k
  have kernel : U = g.ker := by
    ext f
    change f ∈ J^n ↔ g f = 0
    have criterion : f ∈ J^n ↔ ∀ k, f.coeff k ∈ I^(n-k) := fibreBoundaryVariableParameterPowers I n f
    rw [criterion,funext_iff]
    constructor
    · exact fun hf k => Ideal.Quotient.eq_zero_iff_mem.mpr (hf k.val)
    · intro hf k
      by_cases h : k < n
      · exact Ideal.Quotient.eq_zero_iff_mem.mp (hf ⟨k,h⟩)
      · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
  let e := (Submodule.quotEquivOfEq U g.ker kernel).trans (g.quotKerEquivOfSurjective onto)
  exact e.length_eq.trans (Module.length_pi_of_fintype R M)

end
end SquareFreeQuintic
