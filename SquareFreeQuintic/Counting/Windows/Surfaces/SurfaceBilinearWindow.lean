/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneWindowModels
import Mathlib.Tactic

/-! The error along a fixed positive ray of the original surface and its horizontal window row. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- On the original bilinear branch, the error about the explicit
quadratic on each fixed positive ray is bounded by a constant times k. -/
theorem bilinearSurfaceRayError (D : Branch K) (full : fullProjections D 2)
    (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3) (sectionEq : birationalSection D ι P 1 1)
    (l s : ℕ) (hl : 0<l) (hs : 0<s) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop,
      |(biHilbert D.a D.b (l*k) (s*k):ℝ)-
        (3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2)/2*(k:ℝ)^2| ≤ C*k := by
  obtain ⟨d,mixed,_,rays⟩ := branchHilbertExpansion D full.1
  obtain ⟨h₀,h₁,h₂,_⟩ := bilinearSurface D d full mixed ι P sectionEq
  obtain ⟨C,hC,err⟩ := rays l s hl hs
  have volume : mixedVolume 2 d l s=3*(l:ℝ)^2+26*l*s+6*(s:ℝ)^2 := by
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,h₀,h₁,h₂]
  refine ⟨C,hC,?_⟩
  filter_upwards [err,eventually_gt_atTop (0:ℕ)] with k bound pos
  have nz : (k:ℝ)≠0 := by positivity
  simpa only [volume,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat,
    show (k:ℝ)^2/k=k by field_simp] using bound

/-- The birational (1,1) surface has horizontal degree 70 and satisfies
the short-lattice threshold on every layer of both windows. -/
theorem bilinearSurfaceHorizontalBudget (D : Branch K) (full : fullProjections D 2)
    (ι : Fin 3 ↪ Fin 5) (P : BiPoly 3) (sectionEq : birationalSection D ι P 1 1)
    (d : ℕ → ℕ) (mixed : MixedDegrees D 2 d) :
    mixedVolume 2 d 2 1=70 ∧ ∀ η j : ℝ,0≤j →
      shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
        (leftWindowGridWeight (5-2*η)+j) (1/2)<0.0837+j := by
  obtain ⟨h₀,h₁,h₂,_⟩ := bilinearSurface D d full mixed ι P sectionEq
  have degree : mixedVolume 2 d 2 1=70 := by
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,h₀,h₁,h₂]
  exact ⟨degree,fun η j hj => planeWindowHorizontalBudget d η j hj (by rw [degree]; norm_num)⟩

end
end SquareFreeQuintic
