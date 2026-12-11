/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySurfaceProduct
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Tactic

/-! Coordinate projections of a cubic left image contained in a plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Submodule Module Filter
noncomputable section

/-- Any three retained left coordinates on a full surface give exactly
the homogeneous ternary Hilbert dimensions in every degree. -/
theorem cubicSpanTripleHilbert {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) (n : ℕ) :
    finrank ℂ ((span ℂ (Set.range (D.a ∘ I)))^n : Submodule ℂ K)=(n+2).choose 2 := by
  let U := homogeneousSubmodule (Fin 3) ℂ n
  let f := (aeval (R := ℂ) (D.a ∘ I)).toLinearMap
  have inj : Function.Injective (f.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    exact Subtype.ext (planeBranchHomogeneousFaithful D full I p.property hp)
  have rank := (LinearEquiv.ofInjective _ inj).finrank_eq.symm
  rw [LinearMap.range_domRestrict] at rank
  rw [←TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow (D.a ∘ I) n]
  change finrank ℂ (U.map f)=(n+2).choose 2
  rw [rank,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
  rw [show 3+n-1=n+2 by omega]
  exact Nat.choose_symm_of_eq_add rfl

/-- A full surface whose actual left image has degree different from one
spans at least a projective three-space. -/
theorem surfaceSpanAtLeastFour {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ} (deg : projectedDegree D.a 2 e) (ne : e ≠ 1) :
    4≤finrank ℂ (span ℂ (Set.range D.a)) := by
  classical
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let U := span ℂ (Set.range (D.a ∘ I))
  let V := span ℂ (Set.range D.a)
  let _ : Module.Finite ℂ V := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range D.a))
  have rU : finrank ℂ U=3 := by
    have h := cubicSpanTripleHilbert D full I 1
    rw [pow_one] at h; exact h
  have sub : U≤V := span_mono (by rintro _ ⟨i,rfl⟩; exact Set.mem_range_self _)
  by_contra! small
  have eqn : U=V := Submodule.eq_of_le_of_finrank_le sub (by change finrank ℂ V<4 at small; omega)
  have h (n : ℕ) : biHilbert D.a (fun _ => 1) n 0=(n+2).choose 2 := by
    rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
    change finrank ℂ (V^n : Submodule ℂ K)=_
    rw [←eqn]; exact cubicSpanTripleHilbert D full I n
  obtain ⟨b,c,vals⟩ := fibreBoundaryBaseHilbertQuadratic D.a D.normalized.1 e deg
  obtain ⟨N,after⟩ := eventually_atTop.mp vals
  have val (n : ℕ) (hn : N≤n) := after n hn
  have e₀ := val N le_rfl
  have e₁ := val (N+1) (by omega)
  have e₂ := val (N+1+1) (by omega)
  rw [h] at e₀ e₁ e₂
  rw [show N+1+2=(N+2)+1 by omega,Nat.choose_succ_succ' (N+2) 1,Nat.choose_one_right] at e₁
  rw [show N+1+1+2=(N+2)+1+1 by omega,Nat.choose_succ_succ' (N+2+1) 1,Nat.choose_one_right,
    Nat.choose_succ_succ' (N+2) 1,Nat.choose_one_right] at e₂
  push_cast at e₀ e₁ e₂
  apply ne
  have equal : (e:ℝ)=1 := by
    linear_combination -e₂ + 2*e₁ - e₀
  exact_mod_cast equal

/-- A full surface whose actual left projection has degree three spans at
least a projective three-space. In particular this rules out the plane
after the single-block degree has been identified with H². -/
theorem cubicSpanNotPlane {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (deg : projectedDegree D.a 2 3) :
    4≤finrank ℂ (span ℂ (Set.range D.a)) := surfaceSpanAtLeastFour D full deg (by decide)

end
end SquareFreeQuintic
