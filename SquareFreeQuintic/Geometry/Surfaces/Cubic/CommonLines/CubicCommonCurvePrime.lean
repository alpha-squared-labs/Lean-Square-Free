/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Affine primes and the parameter of a common coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

private theorem algebraicComplexScalar {L : Type*} [Field L] [Algebra ℂ L] {z : L}
    (h : IsAlgebraic ℂ z) : ∃ s : ℂ, algebraMap ℂ L s = z := by
  have integral := h.isIntegral
  have degree := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible integral)
  have ev := minpoly.aeval ℂ z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one degree, (minpoly.monic integral).leadingCoeff,
    Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    add_eq_zero_iff_eq_neg] at ev
  exact ⟨_, (map_neg _ _).trans ev.symm⟩

/-- A nonmaximal affine prime has a transcendental coordinate in its
residue field. The generators are the affine ratios used in the chart. -/
theorem affineResidueTranscendental {σ A L : Type*} [CommRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L] (x : σ → A) (generates : Function.Surjective (aeval (R := ℂ) x))
    (f : A →ₐ[ℂ] L) (notMaximal : ¬(RingHom.ker f.toRingHom).IsMaximal) :
    ∃ j, Transcendental ℂ (f (x j)) := by
  classical
  by_contra! h
  have alg (i : σ) : IsAlgebraic ℂ (f (x i)) := Classical.not_not.mp (h i)
  choose z hz using fun i => algebraicComplexScalar (alg i)
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] A := aeval x
  let ψ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ := aeval z
  have comp : f.comp φ = (Algebra.ofId ℂ L).comp ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, φ, ψ, aeval_X, Algebra.ofId_apply] using (hz i).symm
  have ker : RingHom.ker φ.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro g hg
    have value := DFunLike.congr_fun comp g
    change φ g = 0 at hg
    change f (φ g) = algebraMap ℂ L (ψ g) at value
    rw [hg, map_zero] at value
    exact (map_eq_zero_iff _ (RingHom.injective (algebraMap ℂ L))).mp value.symm
  let f₀ := AlgHom.liftOfSurjective φ generates ψ ker
  have factors : f = (Algebra.ofId ℂ L).comp f₀ := by
    ext a
    obtain ⟨p, rfl⟩ := generates a
    have hp := DFunLike.congr_fun comp p
    change f (φ p) = algebraMap ℂ L (f₀ (φ p))
    rw [AlgHom.liftOfSurjective_apply]
    exact hp
  have same : RingHom.ker f.toRingHom = RingHom.ker f₀.toRingHom := by
    rw [factors]
    ext a
    exact map_eq_zero_iff _ (RingHom.injective (algebraMap ℂ L))
  exact notMaximal (same.symm ▸ RingHom.ker_isMaximal_of_surjective f₀.toRingHom
    (fun a => ⟨algebraMap ℂ A a, by simp⟩))

/-- The coordinates of a common line after one of its three live
coordinates is set to one. -/
def cubicCommonLineCoordinates (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    Fin 5 → Polynomial ℂ :=
  cubicCommonSpaceLift r c ![0, 0, Polynomial.X, 1]

/-- Two coordinate zeros and the linear relation recover the entire
normalized tuple from its parameter. -/
theorem cubicCommonLineCoordinatesEval {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0) (w : Fin 5 → R)
    (zero₀ : w (r 0) = 0) (zero₁ : w (r 1) = 0) (pivot : w (r 4) = 1)
    (relation : ∑ i, algebraMap ℂ R (c i) * w i = 0) :
    (Polynomial.aeval (w (r 2))) ∘ cubicCommonLineCoordinates r c = w := by
  rw [cubicCommonLineCoordinates, cubicCommonSpaceLiftMap]
  have coords :
      (Polynomial.aeval (w (r 2)) : Polynomial ℂ →ₐ[ℂ] R) ∘ ![0, 0, Polynomial.X, 1] =
        w ∘ cubicCommonPlaneCoordinates r := by
    funext j
    fin_cases j
    · change Polynomial.aeval (w (r 2)) (0 : Polynomial ℂ) = w (r 0)
      rw [map_zero, zero₀]
    · change Polynomial.aeval (w (r 2)) (0 : Polynomial ℂ) = w (r 1)
      rw [map_zero, zero₁]
    · exact Polynomial.aeval_X _
    · change Polynomial.aeval (w (r 2)) (1 : Polynomial ℂ) = w (r 4)
      rw [map_one, pivot]
  rw [coords, cubicCommonSpaceLiftReconstruct r c live w relation]

/-- At a generic point of a common line, the affine parameter is
transcendental. Its three surviving coordinate ratios are nonzero. -/
theorem cubicCommonLineResidue {L : Type*} [Field L] [Algebra ℂ L]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (w : Fin 5 → L)
    (zero₀ : w (r 0) = 0) (zero₁ : w (r 1) = 0) (pivot : w (r 4) = 1)
    (relation : ∑ i, algebraMap ℂ L (c i) * w i = 0)
    (trans : ∃ j, Transcendental ℂ (w j)) :
    Transcendental ℂ (w (r 2)) ∧ ∀ j, w j = 0 ↔ j = r 0 ∨ j = r 1 := by
  have values := cubicCommonLineCoordinatesEval r c (live _) w zero₀ zero₁ pivot relation
  have param : Transcendental ℂ (w (r 2)) := by
    intro algebraic
    obtain ⟨t, ht⟩ := algebraicComplexScalar algebraic
    obtain ⟨j, hj⟩ := trans
    apply hj
    rw [← congrFun values j]
    change IsAlgebraic ℂ (Polynomial.aeval (w (r 2)) (cubicCommonLineCoordinates r c j))
    rw [← ht, show algebraMap ℂ L t = (Algebra.ofId ℂ L) t from rfl,
      Polynomial.aeval_algHom_apply]
    exact isAlgebraic_algebraMap _
  have nz₂ : w (r 2) ≠ 0 := fun zero => param (zero.symm ▸ isAlgebraic_zero)
  have nz₃ : w (r 3) ≠ 0 := by
    intro zero
    have h := congrFun values (r 3)
    rw [zero] at h
    have eq : cubicCommonLineCoordinates r c (r 3) = 0 := (transcendental_iff.mp param) _ h
    have coeff := congrArg (fun f : Polynomial ℂ => f.coeff 0) eq
    simp [cubicCommonLineCoordinates, cubicCommonSpaceLift, live] at coeff
  refine ⟨param, fun j => ?_⟩
  obtain ⟨k, rfl⟩ := r.surjective j
  rw [r.injective.eq_iff, r.injective.eq_iff]
  fin_cases k <;> simp [zero₀, zero₁, pivot, nz₂, nz₃]

/-- For an affine prime supported on a common line, the two zero
coordinates generate the prime in the original affine ring. -/
theorem cubicCommonLinePrime {A L : Type*} [CommRing A] [Algebra ℂ A] [Field L] [Algebra ℂ L]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0)
    (x : Fin 5 → A) (generates : Function.Surjective (aeval (R := ℂ) x))
    (relation : ∑ i, algebraMap ℂ A (c i) * x i = 0) (pivot : x (r 4) = 1)
    (f : A →ₐ[ℂ] L) (zero₀ : f (x (r 0)) = 0) (zero₁ : f (x (r 1)) = 0)
    (param : Transcendental ℂ (f (x (r 2)))) :
    RingHom.ker f.toRingHom = Ideal.span {x (r 0), x (r 1)} := by
  let J : Ideal A := Ideal.span {x (r 0), x (r 1)}
  have inc : J ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr
    (Set.insert_subset zero₀ (Set.singleton_subset_iff.mpr zero₁))
  let q := Ideal.Quotient.mkₐ ℂ J
  let g := Ideal.Quotient.liftₐ J f inc
  let w := q ∘ x
  have eval₀ : w (r 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have eval₁ : w (r 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have line := cubicCommonLineCoordinatesEval r c live w eval₀ eval₁
    (by simp [w, pivot]) (by
      simpa only [w, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero]
        using congrArg q relation)
  have eq : q.comp (aeval x) =
      (Polynomial.aeval (w (r 2))).comp (aeval (cubicCommonLineCoordinates r c)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [AlgHom.comp_apply, aeval_X, w, Function.comp_apply] using (congrFun line j).symm
  refine le_antisymm (fun a ha => ?_) inc
  obtain ⟨P, rfl⟩ := generates a
  let p := aeval (cubicCommonLineCoordinates r c) P
  have value : q (aeval x P) = Polynomial.aeval (w (r 2)) p := DFunLike.congr_fun eq P
  have zero : Polynomial.aeval (f (x (r 2))) p = 0 := by
    change f (aeval x P) = 0 at ha
    change g (q (aeval x P)) = 0 at ha
    rw [value, ← Polynomial.aeval_algHom_apply] at ha
    exact ha
  have pZero := (transcendental_iff.mp param) p zero
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (aeval x P) = 0
  rw [value, pZero, map_zero]

/-- The prime of a common line is independent of which live coordinate
serves as the affine pivot. -/
theorem cubicCommonLinePrimeAtPivot {A L : Type*} [CommRing A] [Algebra ℂ A]
    [Field L] [Algebra ℂ L] (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (x : Fin 5 → A) (generates : Function.Surjective (aeval (R := ℂ) x))
    (relation : ∑ i, algebraMap ℂ A (c i) * x i = 0) (p : Fin 5) (pivot : x p = 1)
    (f : A →ₐ[ℂ] L) (zero₀ : f (x (r 0)) = 0) (zero₁ : f (x (r 1)) = 0)
    (trans : ∃ j, Transcendental ℂ (f (x j))) :
    RingHom.ker f.toRingHom = Ideal.span {x (r 0), x (r 1)} ∧
      ∀ j, f (x j) = 0 ↔ j = r 0 ∨ j = r 1 := by
  classical
  let v := r.symm p
  have vp : f (x p) = 1 := by rw [pivot, map_one]
  have vp0 : v ≠ 0 := fun h => one_ne_zero (by
    have eq : p = r 0 := by simpa only [v, Equiv.apply_symm_apply] using congrArg r h
    exact vp.symm.trans (eq ▸ zero₀))
  have vp1 : v ≠ 1 := fun h => one_ne_zero (by
    have eq : p = r 1 := by simpa only [v, Equiv.apply_symm_apply] using congrArg r h
    exact vp.symm.trans (eq ▸ zero₁))
  let s := (Equiv.swap (4 : Fin 5) v).trans r
  have s₀ : s 0 = r 0 := by
    simp [s, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 4) vp0.symm]
  have s₁ : s 1 = r 1 := by
    simp [s, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 4) vp1.symm]
  have s₄ : s 4 = p := by simp [s, v]
  have rel' : ∑ i, algebraMap ℂ L (c i) * f (x i) = 0 := by
    simpa only [map_sum, map_mul, AlgHom.commutes, map_zero] using congrArg f relation
  obtain ⟨param, support⟩ := cubicCommonLineResidue s c live (f ∘ x)
    (by simpa only [Function.comp_apply, s₀] using zero₀)
    (by simpa only [Function.comp_apply, s₁] using zero₁)
    (by simpa only [Function.comp_apply, s₄] using vp) rel' trans
  have eq := cubicCommonLinePrime s c (live _) x generates relation
    (by rwa [s₄]) f (by rwa [s₀]) (by rwa [s₁]) param
  exact ⟨by simpa only [s₀, s₁] using eq,
    fun j => by simpa only [s₀, s₁, Function.comp_apply] using support j⟩

/-- In the plane section through a common line the residual linear
factor is nonzero over the line's generic point. -/
theorem cubicCommonLineResidualFactor {L : Type*} [Field L] [Algebra ℂ L]
    (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (w : Fin 5 → L)
    (zero₀ : w (r 0) = 0) (zero₁ : w (r 1) = 0) (pivot : w (r 4) = 1)
    (relation : ∑ i, algebraMap ℂ L (c i) * w i = 0)
    (param : Transcendental ℂ (w (r 2))) (A B : ℂ) (bnz : B ≠ 0) :
    algebraMap ℂ L A * w (r 2) + algebraMap ℂ L B * w (r 3) ≠ 0 := by
  intro zero
  let y := cubicCommonLineCoordinates r c
  let E : Polynomial ℂ →ₐ[ℂ] L := Polynomial.aeval (w (r 2))
  have values (j : Fin 5) : E (y j) = w j :=
    congrFun (cubicCommonLineCoordinatesEval r c (live _) w zero₀ zero₁ pivot relation) j
  have eq : E (Polynomial.C A * y (r 2) + Polynomial.C B * y (r 3)) = 0 := by
    simpa only [map_add, map_mul, E, Polynomial.aeval_C, values] using zero
  have coeff := congrArg (fun f : Polynomial ℂ => f.coeff 0) ((transcendental_iff.mp param) _ eq)
  simp [y, cubicCommonLineCoordinates, cubicCommonSpaceLift, bnz, live] at coeff

end
end SquareFreeQuintic
