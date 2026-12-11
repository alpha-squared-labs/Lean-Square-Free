/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreLineChoice
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polynomial conditions on the slopes of the two hyperplanes. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- A vector-valued affine linear condition which is nonzero in at least
one coefficient is detected on a nonempty scalar polynomial open set.
The coefficient space need not be finite-dimensional. -/
theorem fibreCentreSlopePolynomial {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : V) (y : Fin r → V) (live : a ≠ 0 ∨ ∃ j, y j ≠ 0) :
    ∃ P : MvPolynomial (Fin r) ℂ, P ≠ 0 ∧
      ∀ u, eval u P ≠ 0 → a - ∑ j, u j • y j ≠ 0 := by
  classical
  have dual : ∃ L : Module.Dual ℂ V, L a ≠ 0 ∨ ∃ j, L (y j) ≠ 0 := by
    rcases live with ha | ⟨j,hj⟩
    · obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero ℂ ha
      exact ⟨L,Or.inl hL⟩
    · obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero ℂ hj
      exact ⟨L,Or.inr ⟨j,hL⟩⟩
  obtain ⟨L,hL⟩ := dual
  let P : MvPolynomial (Fin r) ℂ := C (L a) - ∑ j, X j * C (L (y j))
  have value (u : Fin r → ℂ) : eval u P = L a - ∑ j, u j * L (y j) := by simp [P]
  refine ⟨P,?_,fun u hu hz => hu ?_⟩
  · intro zero
    have vanish (u) := (value u).symm.trans (by rw [zero,map_zero])
    have constant : L a = 0 := by simpa using vanish (0 : Fin r → ℂ)
    rcases hL with ha | ⟨j,hj⟩
    · exact ha constant
    · exact hj (by simpa [constant,Pi.single_apply,ite_mul] using vanish (Pi.single j 1))
  · rw [value]
    simpa using congrArg L hz

/-- A single parameter avoids every hypersurface in a countable family
over ℂ, including when the indexing type is empty. -/
theorem fibreCentreCountableSlopes {ι : Type} [Countable ι] (r : ℕ)
    (P : ι → MvPolynomial (Fin r) ℂ) (live : ∀ j,P j ≠ 0) :
    ∃ u, ∀ j, eval u (P j) ≠ 0 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl empty => exact ⟨0,fun j => isEmptyElim j⟩
  | inr inhabited =>
    obtain ⟨f,onto⟩ := exists_surjective_nat ι
    let : Uncountable ℂ := Set.not_countable_univ_iff.mp not_countable_complex
    obtain ⟨u,good⟩ := fibreCentreSimultaneousChoice r (P ∘ f) (fun j => live (f j))
    exact ⟨u,fun j => (onto j).choose_spec ▸ good (onto j).choose⟩

end
end SquareFreeQuintic
