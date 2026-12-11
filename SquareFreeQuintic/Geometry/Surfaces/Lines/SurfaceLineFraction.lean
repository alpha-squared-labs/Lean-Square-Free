/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Lines.SurfaceLineTwoCharts
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-! Restriction of a fraction from a surface chart to its generic line. -/

@[expose] public section
namespace SquareFreeQuintic

open IsLocalRing MvPolynomial
noncomputable section

/-- A fraction in a surface chart, with a denominator nonzero at one
point of the line, restricts to the quotient of the two polynomials on the
line. The evaluation agrees with the actual fraction in the surface field. -/
theorem affineLineResidueOfFraction {σ A R K : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [IsLocalRing R] [Field K] [Algebra ℂ K]
    (x : σ → A) (generates : Function.Surjective (aeval (R := ℂ) x))
    (g : A →ₐ[ℂ] K) (h : R →ₐ[ℂ] K) (inj : Function.Injective h)
    (w : σ → R) (ratios : ∀ i, g (x i) = h (w i))
    (line : A →ₐ[ℂ] Polynomial ℂ) (t : ResidueField R) (trans : Transcendental ℂ t)
    (evalLine : ∀ i, Polynomial.aeval t (line (x i)) = residue R (w i))
    (z : R) (a b : A) (u : ℂ) (live : (line b).eval u ≠ 0)
    (value : h z = g a / g b) :
    residue R z = Polynomial.aeval t (line a) / Polynomial.aeval t (line b) := by
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] A := aeval x
  let ψ : MvPolynomial σ ℂ →ₐ[ℂ] R := aeval w
  let red := IsScalarTower.toAlgHom ℂ R (ResidueField R)
  have comp : g.comp φ = h.comp ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, φ, ψ, aeval_X] using ratios i
  have inc : RingHom.ker φ.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro f hf
    change φ f = 0 at hf
    change ψ f = 0
    apply inj
    have eq := DFunLike.congr_fun comp f
    change g (φ f) = h (ψ f) at eq
    rw [← eq, hf, map_zero, map_zero]
  let lift := AlgHom.liftOfSurjective φ generates ψ inc
  have fieldValue (f : A) : h (lift f) = g f := by
    obtain ⟨P, rfl⟩ := generates f
    change h (lift (φ P)) = g (φ P)
    rw [AlgHom.liftOfSurjective_apply]
    exact (DFunLike.congr_fun comp P).symm
  have polynomialValue : red.comp ψ = ((Polynomial.aeval t).comp line).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, φ, ψ, aeval_X, red, IsScalarTower.toAlgHom_apply,
      ResidueField.algebraMap_eq] using (evalLine i).symm
  have residueValue (f : A) : red (lift f) = Polynomial.aeval t (line f) := by
    obtain ⟨P, rfl⟩ := generates f
    change red (lift (φ P)) = Polynomial.aeval t (line (φ P))
    rw [AlgHom.liftOfSurjective_apply]
    exact DFunLike.congr_fun polynomialValue P
  have nonzero : Polynomial.aeval t (line b) ≠ 0 := fun zero =>
    live (by rw [(transcendental_iff.mp trans) _ zero, Polynomial.eval_zero])
  have unit : IsUnit (lift b) := notMem_maximalIdeal.mp (fun mem => nonzero (by
    rw [← residueValue]
    exact (residue_eq_zero_iff _).mpr mem))
  have denom : g b ≠ 0 := by
    rw [← fieldValue]
    exact (unit.map h).ne_zero
  have eq : z * lift b = lift a := by
    apply inj
    rw [map_mul, fieldValue, fieldValue, value, div_mul_cancel₀ _ denom]
  have res := congrArg red eq
  rw [map_mul, residueValue, residueValue] at res
  exact (eq_div_iff nonzero).mpr res

end
end SquareFreeQuintic
