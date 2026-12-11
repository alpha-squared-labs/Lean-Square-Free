/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! The distinct plane components and their degree contribution. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- The vector space over the projective plane spanned by a centre and a
coordinate line. Its two coordinate axes are indexed by `S`. -/
def fibreCentrePlane (o : Fin 5 → ℂ) (S : Finset (Fin 5)) : Submodule ℂ (Fin 5 → ℂ) :=
  Submodule.span ℂ {o} ⊔ Submodule.span ℂ ((fun i => (Pi.single i 1 : Fin 5 → ℂ)) '' (S : Set (Fin 5)))

/-- The two original coordinate axes can be recovered from their plane
through a centre with all coordinates nonzero. -/
theorem fibreCentrePlaneAxes (o : Fin 5 → ℂ) (unit : ∀ i, o i ≠ 0)
    (S : Finset (Fin 5)) (card : S.card=2) (j : Fin 5) :
    (Pi.single j 1 : Fin 5 → ℂ) ∈ fibreCentrePlane o S ↔ j∈S := by
  constructor
  · intro mem
    by_contra outside
    have spare : ∀ (T : Finset (Fin 5)), T.card=2 → ∀ i : Fin 5, ∃ k : Fin 5, k∉T ∧ k≠i := by decide
    obtain ⟨k,hk,kj⟩ := spare S card j
    obtain ⟨x,hx,y,hy,eqn⟩ := Submodule.mem_sup.mp mem
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have vanishes (i : Fin 5) (hi : i∉S) : y i=0 := by
      apply (show Submodule.span ℂ ((fun a => (Pi.single a 1 : Fin 5 → ℂ)) '' (S : Set (Fin 5)))
          ≤ LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i) from ?_) hy
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact Pi.single_eq_of_ne (fun h : i=a => hi (h ▸ ha)) _
    have ck := congrFun eqn k
    change c * o k + y k = (Pi.single j 1 : Fin 5 → ℂ) k at ck
    rw [vanishes k hk,add_zero,Pi.single_eq_of_ne kj] at ck
    obtain rfl := (mul_eq_zero.mp ck).resolve_right (unit k)
    have last := congrFun eqn j
    simp [vanishes j outside] at last
  · intro hj
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,hj,rfl⟩)

/-- Distinct positive coordinate lines give distinct plane components. If
the cone and transverse slice supply each such plane with its generic
weight, the degree of the cycle dominates their sum. -/
theorem fibreCentrePlaneWeightSum (o : Fin 5 → ℂ) (unit : ∀ i, o i≠0)
    (lines : Finset (Finset (Fin 5))) (two : ∀ S∈lines, S.card=2) (m : Finset (Fin 5) → ℕ)
    (components : Finset (Submodule ℂ (Fin 5 → ℂ))) (weight : Submodule ℂ (Fin 5 → ℂ) → ℕ)
    (present : ∀ S∈lines, fibreCentrePlane o S ∈ components)
    (slice : ∀ S∈lines, m S ≤ weight (fibreCentrePlane o S)) :
    ∑ S∈lines, m S ≤ ∑ P∈components, weight P := by
  classical
  have distinct : Set.InjOn (fibreCentrePlane o) (lines : Set (Finset (Fin 5))) := by
    intro S hs T ht eqn
    ext j
    rw [←fibreCentrePlaneAxes o unit S (two S hs) j,eqn,fibreCentrePlaneAxes o unit T (two T ht) j]
  calc
    ∑ S∈lines, m S ≤ ∑ S∈lines, weight (fibreCentrePlane o S) := Finset.sum_le_sum slice
    _ = ∑ P∈lines.image (fibreCentrePlane o), weight P := (Finset.sum_image distinct).symm
    _ ≤ ∑ P∈components, weight P := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr present) (fun _ _ _ => Nat.zero_le _)

end
end SquareFreeQuintic
