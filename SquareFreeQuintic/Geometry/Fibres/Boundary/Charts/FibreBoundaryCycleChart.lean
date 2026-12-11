/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
import Mathlib.LinearAlgebra.Vandermonde

/-! A common chart containing every coordinate vertex and respected by rational descent. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- A shifted power of the five distinct roots supplies a single
normalizing linear form, nonzero at every vertex and at the generic
point. Every rational automorphism permuting the roots permutes its
coefficients in precisely the same way. -/
theorem fibreBoundaryCycleWeights {K : Type} [Field K] [Algebra ℂ K]
    (roots : Fin 5 → ℂ) (distinct : Function.Injective roots) (v : Fin 5 → K) (live : v ≠ 0) :
    ∃ c : Fin 5 → ℂ, (∀ i, c i ≠ 0) ∧ (∑ i, algebraMap ℂ K (c i)*v i ≠ 0) ∧
      ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 5)), (∀ i, σ (roots i) = roots (π i)) →
        ∀ i, σ (c i) = c (π i) := by
  classical
  let excluded := (Nat.cast : ℕ → ℂ) ⁻¹' Set.range roots
  have finite : excluded.Finite := (Set.finite_range roots).preimage (Nat.cast_injective (R := ℂ)).injOn
  obtain ⟨d,off⟩ := finite.exists_notMem
  let t (i) := roots i - (d:ℂ)
  have nt (i) : t i ≠ 0 := fun eqn => off (show (d:ℂ) ∈ Set.range roots from ⟨i,sub_eq_zero.mp eqn⟩)
  have inj : Function.Injective (fun i => algebraMap ℂ K (t i)) :=
    (algebraMap ℂ K).injective.comp (fun _ _ eqn => distinct (sub_left_inj.mp eqn))
  have existsPower : ∃ j : Fin 5, ∑ i, algebraMap ℂ K (t i ^ j.val)*v i ≠ 0 := by
    by_contra! all
    apply live
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj
    intro j
    simpa only [map_pow,mul_comm] using all j
  obtain ⟨j,power⟩ := existsPower
  exact ⟨fun i => t i^j.val,fun i => pow_ne_zero _ (nt i),power,fun σ π move i => by simp [t,move]⟩

/-- On this common chart the semilinear action is a literal permutation
of the normalized coordinates, including when the ordinary coordinate sum vanishes. -/
theorem fibreBoundaryCycleCoordinates {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (nz : ∀ i, v i ≠ 0) (c : Fin 5 → ℂ)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ z, τ (algebraMap ℂ K z) = algebraMap ℂ K (σ z))
    (weights : ∀ i, σ (c i) = c (π i)) (action : ∀ i, τ (v i) = v (π i) / v (π 0)) :
    let s := ∑ i, algebraMap ℂ K (c i)*v i
    ∀ i, τ (v i / s) = v (π i) / s := by
  intro s i
  have scale : τ s = s / v (π 0) := by
    change τ (∑ i, _) = _
    simp only [map_sum,map_mul,coeff,weights,action,mul_div_assoc',←Finset.sum_div]
    rw [Equiv.sum_comp π (fun j => algebraMap ℂ K (c j)*v j)]
  rw [map_div₀,action,scale]
  field_simp [nz]

end
end SquareFreeQuintic
