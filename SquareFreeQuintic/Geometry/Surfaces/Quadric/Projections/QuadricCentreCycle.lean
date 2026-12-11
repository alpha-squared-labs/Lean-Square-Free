/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleSurface
import Mathlib.Tactic

/-! The descent on the pentagon of centres. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- If any centre is on the quadric, the five occupied centres can be
numbered by consecutive support pairs. For that same numbering, the
Galois action on the roots preserves adjacency. -/
theorem quadricLeftCyclicCentreNumbering (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (relation : ∑ i, c i • D.a i = 0)
    (hit : ∃ i j : Fin 5, i ≠ j ∧ fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j)) :
    ∃ e : Equiv.Perm (Fin 5),
      (∀ i j, i ≠ j →
        (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (e i) (e j)) ↔
          j = i+1 ∨ i = j+1)) ∧
      ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
        (∀ i, σ (D.θ (e i)) = D.θ (e (π i))) ∧
        ∀ i, π (i+1) = π i+1 ∨ π (i+1) = π i-1 := by
  classical
  let on (i j : Fin 5) := fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j)
  obtain ⟨ρ, short, long, exclusive⟩ := quadricLeftCentreOrbits D full degree c live relation
  have distances (i j : Fin 5) (apart : i ≠ j) :
      on (ρ i) (ρ j) ↔
        ((j = i+1 ∨ i = j+1) ∧ on (ρ 0) (ρ 1)) ∨
        ((j = i+2 ∨ i = j+2) ∧ on (ρ 0) (ρ 2)) := by
    have cases : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
    constructor
    · intro h
      rcases cases i j apart with eq | eq | eq | eq
      · exact Or.inl ⟨Or.inl eq, (short i).mp (eq ▸ h)⟩
      · exact Or.inl ⟨Or.inr eq, (short j).mp (eq ▸ (leftCentreSymm D.a c _ _).mp h)⟩
      · exact Or.inr ⟨Or.inl eq, (long i).mp (eq ▸ h)⟩
      · exact Or.inr ⟨Or.inr eq, (long j).mp (eq ▸ (leftCentreSymm D.a c _ _).mp h)⟩
    · rintro (⟨eq | eq, h⟩ | ⟨eq | eq, h⟩)
      · exact eq ▸ (short i).mpr h
      · exact (leftCentreSymm D.a c _ _).mpr (eq ▸ (short j).mpr h)
      · exact eq ▸ (long i).mpr h
      · exact (leftCentreSymm D.a c _ _).mpr (eq ▸ (long j).mpr h)
  have someOrbit : on (ρ 0) (ρ 1) ∨ on (ρ 0) (ρ 2) := by
    obtain ⟨i, j, apart, h⟩ := hit
    obtain ⟨a, rfl⟩ := ρ.surjective i
    obtain ⟨b, rfl⟩ := ρ.surjective j
    exact ((distances a b (fun eq => apart (congrArg ρ eq))).mp h).imp And.right And.right
  have active : ∃ d : Fin 5, d ≠ 0 ∧
      ∀ i j, i ≠ j → (on (ρ i) (ρ j) ↔ j = i+d ∨ i = j+d) := by
    rcases someOrbit with h | h
    · exact ⟨1, by decide, fun i j apart => by
        have hn : ¬ on (ρ 0) (ρ 2) := fun other => exclusive ⟨h, other⟩
        simpa [h, hn] using distances i j apart⟩
    · exact ⟨2, by decide, fun i j apart => by
        have hn : ¬ on (ρ 0) (ρ 1) := fun other => exclusive ⟨other, h⟩
        simpa [h, hn] using distances i j apart⟩
  obtain ⟨d, dn, active⟩ := active
  let step : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun i => i*d)
    (Finite.injective_iff_bijective.mp (fiveMultiplicationInjective d dn))
  let e := step.trans ρ
  have adjacent (i j : Fin 5) (apart : i ≠ j) :
      on (e i) (e j) ↔ j = i+1 ∨ i = j+1 := by
    change on (ρ (i*d)) (ρ (j*d)) ↔ _
    have shift (k : Fin 5) : k*d+d = (k+1)*d := by rw [add_mul, one_mul]
    rw [active (i*d) (j*d) ((fiveMultiplicationInjective d dn).ne apart), shift i, shift j]
    exact or_congr (fiveMultiplicationInjective d dn).eq_iff (fiveMultiplicationInjective d dn).eq_iff
  refine ⟨e, adjacent, fun σ => ?_⟩
  obtain ⟨π, τ, coeff, _, action⟩ := D.descent σ
  let P := (e.trans π).trans e.symm
  have reindex (i : Fin 5) : e (P i) = π (e i) := by simp [P]
  refine ⟨P, fun i => by rw [reindex]; exact (action _).1, fun i => ?_⟩
  have apart : i ≠ i+1 := by simp
  have onCentre := (adjacent i (i+1) apart).mpr (Or.inl rfl)
  have moved := quadricLeftCentreConjugate D c live relation σ.toRingEquiv τ π coeff
    (fun k => (action k).2.1) (e.injective.ne apart) onCentre
  have next := (adjacent (P i) (P (i+1)) (P.injective.ne apart)).mp
    (by simpa only [reindex] using moved)
  exact next.imp id (fun h => eq_sub_iff_add_eq.mpr h.symm)

end
end SquareFreeQuintic
