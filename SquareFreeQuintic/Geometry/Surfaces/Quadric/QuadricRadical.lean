/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! The radical of an integral quadric in a projective three-space. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "V" => Fin 4 → ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

private def linearPolynomial (f : V →ₗ[ℂ] ℂ) : P :=
  ∑ i, C (f (Pi.single i 1)) * X i

private theorem linearPolynomialHomogeneous (f : V →ₗ[ℂ] ℂ) :
    (linearPolynomial f).IsHomogeneous 1 :=
  IsHomogeneous.sum univ _ 1 (fun i _ => isHomogeneous_C_mul_X _ i)

private theorem linearPolynomialEval (f : V →ₗ[ℂ] ℂ) (z : V) :
    aeval z (linearPolynomial f) = f z := by
  have sum : (∑ i : Fin 4, z i • Pi.single i (1 : ℂ)) = z := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin 4)).sum_repr z
  conv_rhs => rw [← sum]
  simp [linearPolynomial, smul_eq_mul, mul_comm]

private theorem irreducibleNotTwoSquares (F : P) (irr : Irreducible F) (f g : V →ₗ[ℂ] ℂ)
    (value : ∀ z, aeval z F = f z ^ 2 + g z ^ 2) : False := by
  let L := linearPolynomial (f + Complex.I • g)
  let M := linearPolynomial (f - Complex.I • g)
  have factor : F = L * M := by
    apply MvPolynomial.funext
    intro z
    change aeval z F = aeval z (L * M)
    rw [value, map_mul, linearPolynomialEval, linearPolynomialEval]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (g z)^2 * Complex.I_sq
  have nL : L ≠ 0 := fun h => irr.ne_zero (by rw [factor, h, zero_mul])
  have nM : M ≠ 0 := fun h => irr.ne_zero (by rw [factor, h, mul_zero])
  rcases irr.isUnit_or_isUnit factor with h | h
  · have degree := (linearPolynomialHomogeneous _).totalDegree nL
    exact (by decide : (1:ℕ) ≠ 0) (degree.symm.trans
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2)
  · have degree := (linearPolynomialHomogeneous _).totalDegree nM
    exact (by decide : (1:ℕ) ≠ 0) (degree.symm.trans
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2)

/-- Two radical vectors of an irreducible complex quadratic equation in
four coordinates are proportional if the first is nonzero. -/
theorem homogeneousQuadricRadicalLine (F : P) (irr : Irreducible F)
    (Q : QuadraticForm ℂ V) (form : ∀ z, Q z = aeval z F)
    (u v : V) (live : u ≠ 0)
    (uRad : ∀ z, Q.polarBilin z u = 0) (vRad : ∀ z, Q.polarBilin z v = 0) :
    ∃ t : ℂ, v = t • u := by
  classical
  let : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let B := QuadraticMap.associatedHom ℂ Q
  obtain ⟨b₀, ortho₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℂ Q)
  let e : Fin (finrank ℂ V) ≃ Fin 4 := finCongr (by simp)
  let b := b₀.reindex e
  have ortho (i j : Fin 4) (apart : i ≠ j) : B (b i) (b j) = 0 := by
    simpa only [b, Basis.reindex_apply] using ortho₀ (e.symm.injective.ne apart)
  let x (i : Fin 4) : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  let a (i : Fin 4) := Q (b i)
  let T : Finset (Fin 4) := univ.filter (fun i => a i ≠ 0)
  have diag (z : V) : Q z = ∑ i ∈ T, a i * (x i z)^2 := by
    have value := congrArg (fun H : QuadraticForm ℂ V => H (b.equivFun z))
      (QuadraticMap.basisRepr_eq_of_iIsOrtho Q b ortho)
    change Q (b.equivFun.symm (b.equivFun z)) = _ at value
    rw [LinearEquiv.symm_apply_apply, QuadraticMap.weightedSumSquares_apply] at value
    rw [value]
    simp only [T, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : a i = 0 <;> simp [a] at h ⊢ <;> simp [h, x, pow_two]
  have many : 3 ≤ T.card := by
    by_contra! small
    have cover : ∀ S : Finset (Fin 4), S.card < 3 →
        ∃ i j : Fin 4, i ≠ j ∧ S ⊆ ({i,j} : Finset (Fin 4)) := by decide
    obtain ⟨i, j, ij, inc⟩ := cover T small
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a i) (n := 2) (by decide)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a j) (n := 2) (by decide)
    apply irreducibleNotTwoSquares F irr (r • x i) (s • x j)
    intro z
    rw [← form, diag, sum_subset inc (f := fun k => a k * (x k z)^2) (fun k _ hk => by
      have zero : a k = 0 := by simpa [T] using hk
      rw [zero, zero_mul]), sum_insert (by simp [ij]), sum_singleton,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_pow, mul_pow, hr, hs]
  have coordinates (z : V) (rad : ∀ y, Q.polarBilin y z = 0) {i : Fin 4} (hi : i ∈ T) :
      x i z = 0 := by
    have rel := congrArg (fun H : LinearMap.BilinMap ℂ V ℂ => H (b i) z)
      (QuadraticMap.two_nsmul_associated ℂ Q)
    have vanish : B (b i) z = 0 := by
      change (2 • B) (b i) z = Q.polarBilin (b i) z at rel
      simp only [rad, two_nsmul, LinearMap.add_apply] at rel
      linear_combination rel / 2
    have hz : B (b i) z = (x i z) * a i := by
      conv_lhs => rw [← b.sum_repr z, map_sum]
      rw [sum_eq_single i]
      · rw [map_smul, QuadraticMap.associated_eq_self_apply]
        rfl
      · intro j _ hj
        rw [map_smul, ortho i j hj.symm, smul_zero]
      · simp
    exact (mul_eq_zero.mp (hz.symm.trans vanish)).resolve_right (by simpa [T] using hi)
  have small : (univ \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, zeros⟩ := card_le_one_iff_subset_singleton.mp small
  have only (i : Fin 4) (off : i ≠ k) : i ∈ T := by
    by_contra notMem
    exact off (by simpa using zeros (by simp [notMem] : i ∈ univ \ T))
  have atK : x k u ≠ 0 := by
    intro eq
    apply live
    apply b.equivFun.injective
    funext i
    by_cases h : i = k
    · simpa [h, x] using eq
    · simpa [x] using coordinates u uRad (only i h)
  refine ⟨x k v / x k u, b.equivFun.injective ?_⟩
  rw [map_smul]
  funext i
  change x i v = (x k v / x k u) * x i u
  by_cases eq : i = k
  · subst i
    exact (div_mul_cancel₀ _ atK).symm
  rw [coordinates v vRad (only i eq), coordinates u uRad (only i eq), mul_zero]

/-- Invariance of the quadric along a direction on its zero locus
characterizes the radical direction. -/
theorem homogeneousQuadricRadicalOfTranslation (F : P) (hom : F.IsHomogeneous 2)
    (irr : Irreducible F) (Q : QuadraticForm ℂ V) (form : ∀ z, Q z = aeval z F)
    (v : V) (on : Q v = 0) (translates : ∀ y, Q y = 0 → Q (y + v) = 0) :
    ∀ z, Q.polarBilin z v = 0 := by
  let L := linearPolynomial (LinearMap.flip Q.polarBilin v)
  let I : Ideal P := Ideal.span {F}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime irr.prime
  have mem : L ∈ I := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
    intro y hy
    have point : Q y = 0 := (form y).trans (hy F (Ideal.subset_span (by simp)))
    rw [linearPolynomialEval]
    change QuadraticMap.polar Q y v = 0
    rw [QuadraticMap.polar, translates y point, point, on, sub_zero, sub_zero]
  have zero : L = 0 := by
    by_contra nz
    obtain ⟨G, eq⟩ := Ideal.mem_span_singleton.mp mem
    have gn : G ≠ 0 := fun h => nz (by rw [eq, h, mul_zero])
    have deg := congrArg totalDegree eq
    rw [(linearPolynomialHomogeneous _).totalDegree nz, totalDegree_mul_of_isDomain irr.ne_zero gn,
      hom.totalDegree irr.ne_zero] at deg
    omega
  intro z
  change (LinearMap.flip Q.polarBilin v) z = 0
  rw [← linearPolynomialEval, show linearPolynomial (LinearMap.flip Q.polarBilin v) = 0 from zero, map_zero]

end
end SquareFreeQuintic
