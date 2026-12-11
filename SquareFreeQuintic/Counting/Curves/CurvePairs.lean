/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry
public import SquareFreeQuintic.Arithmetic.NumberFields.NumberField

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

def onBranch (D : Branch K) (a b : Fin 5 → ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∀ P ∈ imageIdeal D (Function.Embedding.refl _),
    MvPolynomial.eval (Sum.elim a b) P = 0

/-- The geometric zero set of L₀ on the projective curve consists of one point. -/
def uniqueInfinity (D : Branch K) : Prop :=
  ∃ a b : Fin 5 → ℂ, onBranch D a b ∧ (∀ i, a i ^ 2 * b i = a 0 ^ 2 * b 0) ∧
    ∀ a' b', onBranch D a' b' → (∀ i, a' i ^ 2 * b' i = a' 0 ^ 2 * b' 0) →
      ∃ u v : ℂˣ, ∀ i, a' i = (u : ℂ) * a i ∧ b' i = (v : ℂ) * b i

variable {L : Type} [Field L] [NumberField L]

/-- Count (n,p) once, allowing any balanced representative from a fixed ideal class.
Here m is the norm of its fixed integral representative. -/
def curvePairs (D : Branch K) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (μ m : ℕ)
    (A C X P : ℝ) : Set (ℕ × ℕ) := {u |
  A*X < (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ 2*A*X ∧ u.2.Prime ∧ P ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) < 2*P ∧
  ∃ α β : 𝓞 L, α^2 * β = (μ : 𝓞 L) * ((u.1 : 𝓞 L) - θ) ∧
    (Algebra.norm ℤ α).natAbs = u.2*m ∧
    (∀ i, comparable C ‖σ i (α : L)‖ (P^(1/5 : ℝ)) ∧
      comparable C ‖σ i (β : L)‖ (X * P^(-2/5 : ℝ))) ∧
    onBranch D (fun i => σ i (α : L)) (fun i => σ i (β : L))}

end
end SquareFreeQuintic
