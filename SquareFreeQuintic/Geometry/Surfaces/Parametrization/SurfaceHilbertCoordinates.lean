/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearSurface
public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceBaseInterpolation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! The bihomogeneous coordinate spans on the explicit parameter surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
open scoped Topology
noncomputable section

/-- Values of the monomials of a fixed bidegree at the chosen coordinates. -/
def biMonomialValues {K : Type*} [CommSemiring K] {h : ℕ} (a b : Fin h → K) (l s : ℕ) : Set K :=
  {v : K | ∃ I J : Fin h → ℕ, (∑ i, I i) = l ∧ (∑ i, J i) = s ∧ v = ∏ i, a i ^ I i * b i ^ J i}

/-- Hilbert function on the generic point, with both blocks of sections retained. -/
def biHilbert {K : Type*} [CommSemiring K] [Algebra ℂ K] {h : ℕ} (a b : Fin h → K) (l s : ℕ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (biMonomialValues a b l s))

/-- Injective evaluation and separate nonzero changes of projective scale
preserve every bihomogeneous Hilbert value. -/
theorem biHilbertScaledImage {A K : Type*} [CommSemiring A] [CommSemiring K] [IsDomain K] [Algebra ℂ A] [Algebra ℂ K]
    (f : A →ₐ[ℂ] K) (hf : Function.Injective f) {h : ℕ} (a b : Fin h → A) (a' b' : Fin h → K)
    (u v : K) (un : u ≠ 0) (vn : v ≠ 0) (ha : ∀ i, f (a i) = u*a' i) (hb : ∀ i, f (b i) = v*b' i)
    (l s : ℕ) : biHilbert a b l s = biHilbert a' b' l s := by
  let d := u^l*v^s
  have dn : d ≠ 0 := mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ vn)
  let g := LinearMap.mulLeft ℂ d
  have gi : Function.Injective g := mul_right_injective₀ dn
  have term (I J : Fin h → ℕ) (hl : ∑ i, I i = l) (hs : ∑ i, J i = s) :
      f (∏ i, a i ^ I i * b i ^ J i) = g (∏ i, a' i ^ I i * b' i ^ J i) := by
    change f _ = (u^l*v^s)*_
    simp only [map_prod,map_mul,map_pow,ha,hb,mul_pow]
    simp_rw [mul_mul_mul_comm (u^_) _ (v^_) _]
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum,hl,hs]
  have spanImage : f '' biMonomialValues a b l s = g '' biMonomialValues a' b' l s := by
    ext p
    constructor
    · rintro ⟨_,⟨I,J,hl,hs,rfl⟩,rfl⟩
      exact ⟨_,⟨I,J,hl,hs,rfl⟩,(term I J hl hs).symm⟩
    · rintro ⟨_,⟨I,J,hl,hs,rfl⟩,rfl⟩
      exact ⟨_,⟨I,J,hl,hs,rfl⟩,term I J hl hs⟩
  have left := (Submodule.equivMapOfInjective f.toLinearMap hf (Submodule.span ℂ (biMonomialValues a b l s))).finrank_eq
  have right := (Submodule.equivMapOfInjective g gi (Submodule.span ℂ (biMonomialValues a' b' l s))).finrank_eq
  rw [Submodule.map_span] at left right
  exact left.trans ((congrArg (fun T : Set K => Module.finrank ℂ (Submodule.span ℂ T)) spanImage).trans right.symm)

/-- The five a-sections of bidegree (1,4) and the five b-sections of
bidegree (4,2) on the affine parameter chart. The inner variable is n. -/
def diagonalSurfaceSections (θ A B : Fin 5 → ℂ) : (Fin 5 → ℂ[X][X]) × (Fin 5 → ℂ[X][X]) :=
  let q (i : Fin 5) : ℂ[X][X] := C X - C (C (θ i))
  let u (i : Fin 5) : ℂ[X][X] := C (C (A i))+C (C (B i))*X
  (surfaceClearedRatios q u,surfaceClearedRatios (fun i => u i^2) q)

end
end SquareFreeQuintic
