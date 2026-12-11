/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PrimeBlocks

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section

/-- Fixed data of a box and its ordered patch construction. The
cover sees the full set in the new zero locus. The changing prime
block enters only in the computation of evaluation kernels. -/
structure GridPatchPlan (K ι σ : Type*) [Field K] (d : ℕ) where
  box : Finset ι
  direction : ι → PrimitiveGridBlock × PrimitiveGridBlock
  onPatch : σ → ι → Prop
  sections : ℕ → σ → Fin d → MvPolynomial (Fin 5 ⊕ Fin 5) K
  cover : ℕ → σ → Submodule K (Fin d → K) → Finset ι → List σ
  onComponent : σ → ι → Prop := onPatch

variable {K ι σ : Type*} [Field K] {d : ℕ}

def patchEvaluation (D : GridPatchPlan K ι σ d) (i : ℕ) (s : σ) (a : ι) :
    (Fin d → K) →ₗ[K] K :=
  dotProductBilin K K (fun j => eval (Sum.elim (fun k => ((D.direction a).1.val k : K))
    (fun k => ((D.direction a).2.val k : K))) (D.sections i s j))

/-- The state keeps the chosen patch and the entire preceding evaluation
kernel. Hence equality of state lists implies equality of the kernels too. -/
abbrev GridPatchState (K σ : Type*) [Field K] (d : ℕ) := Option σ × Submodule K (Fin d → K)

/-- Evaluation kernel on a whole projective residue class inside one patch. -/
def patchClassKernel (D : GridPatchPlan K ι σ d) (u : ι) (i : ℕ)
    (state : GridPatchState K σ d) (primes : Finset ℕ) : Submodule K (Fin d → K) :=
  match state.1 with
  | none => ⊤
  | some s => cellKernel (patchEvaluation D i s) {v | v ∈ D.box ∧ D.onPatch s v ∧
      pairedResidueClass primes (D.direction u) (D.direction v)}

theorem patchClassKernel_mono (D : GridPatchPlan K ι σ d) (u : ι) (i : ℕ)
    (state : GridPatchState K σ d) {P Q : Finset ℕ} (sub : P ⊆ Q) :
    patchClassKernel D u i state P ≤ patchClassKernel D u i state Q := by
  rcases state with ⟨_|s,W⟩
  · exact le_rfl
  apply cellKernel_mono
  exact fun v ⟨hv,hp,h⟩ => ⟨hv,hp,fun p mem => h p (sub mem)⟩

/-- For a fixed point u, recompute the complete kernel on its *whole* current
class. Other blocks stay fixed; this block enters from stage start onwards. -/
def patchResidueKernel (D : GridPatchPlan K ι σ d) (u : ι) (other : ℕ → Finset ℕ) (start i : ℕ)
    (state : GridPatchState K σ d) (S : Finset ℕ) : Submodule K (Fin d → K) :=
  patchClassKernel D u i state (other i ∪ (if start ≤ i then S else ∅))

/-- Cut the parent by its full kernel, intersect with the original box,
and choose the first child containing u in the fixed cover order. -/
def patchResidueNext (D : GridPatchPlan K ι σ d) (u : ι) (i : ℕ) (state : GridPatchState K σ d)
    (W : Submodule K (Fin d → K)) : GridPatchState K σ d := by
  classical
  refine (state.1.bind (fun s => ?_), W)
  let full := D.box.filter fun v => D.onComponent s v ∧ ∀ f ∈ W, patchEvaluation D i s v f = 0
  exact (D.cover i s W full).find? (fun t => decide (D.onPatch t u))

private theorem patchKernel_mono (D : GridPatchPlan K ι σ d) (u : ι) (other : ℕ → Finset ℕ) (start i : ℕ)
    (state : GridPatchState K σ d) {S T : Finset ℕ} (sub : S ⊆ T) :
    patchResidueKernel D u other start i state S ≤ patchResidueKernel D u other start i state T := by
  apply patchClassKernel_mono
  by_cases e : start ≤ i
  · simpa [e] using Finset.union_subset_union (Finset.Subset.refl (other i)) sub
  · simp [e]

/-- Deleting primes can only increase the lexicographically encoded ranks.
If the code stays equal the complete kernel and first chosen patch at every
stage are the same, so every deterministic path obstruction is preserved. -/
theorem patchDeletionPath (D : GridPatchPlan K ι σ d) (u : ι) (other : ℕ → Finset ℕ)
    (start n i : ℕ) (state : GridPatchState K σ d) {S T : Finset ℕ} (sub : S ⊆ T) :
    let W := patchResidueKernel D u other start
    let next := patchResidueNext D u
    adaptiveCode W next n i state T ≤ adaptiveCode W next n i state S ∧
      adaptiveCode W next n i state S < (d+1)^n ∧
      (adaptiveCode W next n i state T = adaptiveCode W next n i state S →
        adaptiveStates W next n i state T = adaptiveStates W next n i state S) := by
  intro W next
  have h := adaptiveCode_mono_stable W next S T (fun t s => patchKernel_mono D u other start t s sub) n i state
  exact ⟨h.1,by simpa using adaptiveCode_lt W next n i state S,h.2⟩

/-- The finite average bad fraction for the actual path. The supplied bound
is on the integer obstructions, before choosing the deleted prime. -/
theorem patchDeletionAverage (D : GridPatchPlan K ι σ d) (u : ι) (other : ℕ → Finset ℕ)
    (start n : ℕ) (state : GridPatchState K σ d) (minor : GridPatchState K σ d → ℤ)
    (pool : Finset ℕ) (prime : ∀ p ∈ pool, p.Prime) (X ζ B : ℝ) (hX : 1 < X) (hζ : 0 < ζ)
    (large : ∀ p ∈ pool, X^ζ ≤ (p : ℝ))
    (bounded : ∀ S ⊆ pool, ∀ t ∈ adaptiveStates (patchResidueKernel D u other start)
      (patchResidueNext D u) n 0 state S, minor t ≠ 0 ∧ |(minor t : ℝ)| ≤ X^B)
    (ell T : ℕ) (hT : 0 < T) (size : ell+T < pool.card) :
    let path := adaptiveStates (patchResidueKernel D u other start) (patchResidueNext D u) n 0 state
    let bad := fun S => pool.filter fun p : ℕ => (p : ℤ) ∣ ((path S).map minor).prod
    (∑ j ∈ Finset.range T, badFraction pool (ell+j+1) bad) / (T : ℝ) ≤
      (((d+1)^n : ℕ) : ℝ)/T + (⌊(B*(n+1 : ℕ))/ζ⌋₊ : ℝ)/((pool.card : ℝ)-(ell+T)) := by
  intro path bad
  simpa only [Module.finrank_pi, Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] using adaptive_deletion_bound (patchResidueKernel D u other start)
      (patchResidueNext D u) (fun i s _ _ sub => patchKernel_mono D u other start i s sub)
      minor n state pool prime X ζ B hX hζ large bounded ell T hT size

end
end SquareFreeQuintic
