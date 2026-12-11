/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonRightMultiplicity
import Mathlib.Tactic

/-! The support of a right-coordinate divisor on the actual left charts. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- At mixed degree six, any right-coordinate zero over a nonmaximal
prime of an actual left affine chart lies over one of the three counted
common lines. The conclusion identifies the prime in the affine ring. -/
theorem cubicCommonRightZeroForcesLine (D : Branch K) (dim : Algebra.trdeg ℂ K = 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (x : Fin 5 → A) (generates : Function.Surjective (aeval (R := ℂ) x))
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, algebraMap ℂ A (c i) * x i = 0)
    (p : Fin 5) (xp : x p = 1) (a : A →ₐ[ℂ] R)
    (g : R →ₐ[ℂ] K) (inj : Function.Injective g) (left : ∀ i, g (a (x i)) = D.a i / D.a p)
    (q : Fin 5) (y : Fin 5 → R) (yq : y q = 1) (right : ∀ i, g (y i) = D.b i / D.b q)
    (notMaximal : ¬(RingHom.ker ((IsScalarTower.toAlgHom ℂ R (ResidueField R)).comp a).toRingHom).IsMaximal)
    (t : Fin 5) (vanishes : y (e t) ∈ maximalIdeal R) :
    ∃ k, k ≠ t-1 ∧ k ≠ t ∧
      RingHom.ker ((IsScalarTower.toAlgHom ℂ R (ResidueField R)).comp a).toRingHom =
        Ideal.span {x (e k), x (e (k+1))} ∧
      ∀ j, a (x j) ∈ maximalIdeal R ↔ j = e k ∨ j = e (k+1) := by
  classical
  let red := IsScalarTower.toAlgHom ℂ R (ResidueField R)
  let f := red.comp a
  have trans := affineResidueTranscendental x generates f notMaximal
  obtain ⟨z, hz⟩ := trans
  have pair : ∃ k, k ≠ t-1 ∧ k ≠ t ∧
      a (x (e k)) ∈ maximalIdeal R ∧ a (x (e (k+1))) ∈ maximalIdeal R := by
    by_contra missing
    have sep (k : Fin 5) (before : k ≠ t-1) (here : k ≠ t) :
        a (x (e k)) ∉ maximalIdeal R ∨ a (x (e (k+1))) ∉ maximalIdeal R := by
      by_cases hk : a (x (e k)) ∈ maximalIdeal R
      · exact Or.inr (fun next => missing ⟨k, before, here, hk, next⟩)
      · exact Or.inl hk
    have unit := cubicCommonRightUnitOnSeparatedCurve D dim mixed six e known g inj
      (a ∘ x) y p q z t left right (by simp [xp]) yq hz sep
    exact (notMem_maximalIdeal.mpr unit) vanishes
  obtain ⟨k, before, here, zero₀, zero₁⟩ := pair
  let r := cubicCommonRotation e k
  have r₀ : r 0 = e k := by simp [r, cubicCommonRotation]
  have r₁ : r 1 = e (k+1) := rfl
  have at₀ : f (x (r 0)) = 0 := by
    rw [r₀]
    exact (residue_eq_zero_iff _).mpr zero₀
  have at₁ : f (x (r 1)) = 0 := by
    rw [r₁]
    exact (residue_eq_zero_iff _).mpr zero₁
  obtain ⟨ideal, support⟩ := cubicCommonLinePrimeAtPivot r c live x generates relation p xp f at₀ at₁ ⟨z, hz⟩
  refine ⟨k, before, here, by simpa only [r₀, r₁] using ideal, fun j => ?_⟩
  rw [← residue_eq_zero_iff]
  simpa only [r₀, r₁, f, red, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    ResidueField.algebraMap_eq] using support j

end
end SquareFreeQuintic
