/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! The linear algebra of homogeneous quadratic equations. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

private theorem exponentOfDegreeTwo {ι : Type*} (m : ι →₀ ℕ) (degree : m.degree = 2) :
    ∃ i j, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have nz : m ≠ 0 := by
    rintro rfl
    simp at degree
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp nz
  let n := m - Finsupp.single i 1
  have add : n + Finsupp.single i 1 = m := by
    ext j
    by_cases eq : j = i
    · subst j
      simp only [n, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.zero_apply] at hi ⊢
      omega
    · simp [n, Finsupp.single_eq_of_ne eq]
  have rest : n.sum (fun _ x => x) = 1 := by
    change m.sum (fun _ x => x) = 2 at degree
    rw [← add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at degree
    omega
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff n).mp rest
  exact ⟨j, i, by rw [← add, hj]⟩

/-- A homogeneous quadratic polynomial defines a quadratic form on its
space of coordinate vectors. -/
theorem homogeneousQuadricForm {ι : Type*} (F : MvPolynomial ι ℂ) (hom : F.IsHomogeneous 2) :
    ∃ Q : QuadraticForm ℂ (ι → ℂ), ∀ z, Q z = aeval z F := by
  classical
  have represent (m : ↥F.support) : ∃ Q : QuadraticForm ℂ (ι → ℂ),
      ∀ z, Q z = aeval z (monomial m.val (F.coeff m.val)) := by
    have deg : m.val.degree = 2 := (hom.degree_eq_sum_deg_support m.property).symm
    obtain ⟨i, j, hij⟩ := exponentOfDegreeTwo m.val deg
    refine ⟨F.coeff m.val • QuadraticMap.proj i j, fun z => ?_⟩
    conv_rhs => rw [show m.val = _ from hij, monomial_add_single,
      ← C_mul_X_pow_eq_monomial]
    simp [mul_assoc, hij]
  choose q hq using represent
  refine ⟨∑ m ∈ F.support.attach, q m, fun z => ?_⟩
  rw [sum_apply, sum_congr rfl (fun m _ => hq m z),
    sum_attach F.support (fun d => aeval z (monomial d (F.coeff d)))]
  conv_rhs => rw [F.as_sum]
  rw [map_sum]

/-- A quadratic form is determined by its values on the basis vectors
and on their pairwise differences. -/
theorem quadricFormZeroOfBasisDifferences {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℂ M] (Q : QuadraticForm ℂ M) (b : Module.Basis ι ℂ M)
    (axis : ∀ i, Q (b i) = 0) (differences : ∀ i j, i ≠ j → Q (b i - b j) = 0) :
    Q = 0 := by
  have polar (i j : ι) : Q.polarBilin (b i) (b j) = 0 := by
    by_cases eq : i = j
    · subst j
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, axis, two_smul, add_zero]
    · rw [QuadraticMap.polarBilin_apply_apply]
      have van : QuadraticMap.polar Q (b i) (-b j) = 0 := by
        rw [QuadraticMap.polar, ← sub_eq_add_neg, differences i j eq, Q.map_neg, axis, axis,
          sub_zero, sub_zero]
      exact neg_eq_zero.mp ((Q.polar_neg_right (b i) (b j)).symm.trans van)
  have zero : Q.polarBilin = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simpa using polar i j
  apply QuadraticMap.polarBilin_injective (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0))
  rw [zero]
  ext x y
  simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]

end
end SquareFreeQuintic
