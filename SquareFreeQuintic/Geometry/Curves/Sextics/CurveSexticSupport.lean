/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticRigidity
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-! Marked critical values rule out rotations in the centered coordinate. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial
noncomputable section

/-- The five labeled critical points exhaust the zero set of the derivative.
When the linear coefficient vanishes, the active exponents include 3 and
either 2 or 4. These give the Bézout identities needed for the fixed lattice. -/
theorem sexticCriticalSupport (θ c z : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (values : ∀ i,sexticValue c (z i)=θ i) (critical : ∀ i,sexticSlope c (z i)=0) :
    c 1≠0 ∨ (c 3≠0 ∧ (c 2≠0 ∨ c 4≠0)) := by
  classical
  let g := sexticSlope (fun i => C (c i)) (X : Polynomial ℂ)
  have hdeg : g.natDegree=5 := by
    dsimp [g,sexticSlope]
    compute_degree!
  have nz : g≠0 := by intro h; simp [h] at hdeg
  have ev (t) : g.eval t=sexticSlope c t := by simp [g,sexticSlope]
  have inj : Function.Injective z := by intro i j eqn; apply distinct; rw [←values,←values,eqn]
  let Z := univ.image z
  have card : Z.card=5 := by simp [Z,card_image_of_injective _ inj]
  have sub : Z⊆g.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ((ev _).trans (critical i)))
  have all : Z=g.roots.toFinset := Finset.eq_of_subset_of_card_le sub (by rw [card,←hdeg]; exact g.roots.toFinset_card_le.trans (card_roots' g))
  have noRotation (u : ℂ) (nu : u≠0) (rot : ∀ t,sexticValue c (u*t)=sexticValue c t)
      (slope : ∀ t,u*sexticSlope c (u*t)=sexticSlope c t) : u=1 := by
    have fixed (i) : u*z i=z i := by
      have eqn := slope (z i)
      rw [critical] at eqn
      have root := (mem_roots nz).mpr ((ev _).trans ((mul_eq_zero.mp eqn).resolve_left nu))
      have mem : u*z i∈Z := all ▸ Multiset.mem_toFinset.mpr root
      obtain ⟨j,_,eqj⟩ := mem_image.mp mem
      have same := distinct ((values j).symm.trans (eqj ▸ (rot (z i)).trans (values i)))
      exact eqj.symm.trans (congrArg z same)
    obtain ⟨i,live⟩ : ∃ i,z i≠0 := by
      by_contra! dead
      exact (by decide : (0:Fin 5)≠1) (inj ((dead 0).trans (dead 1).symm))
    exact (mul_eq_right₀ live).mp (fixed i)
  by_cases one : c 1=0
  · right
    constructor
    · intro three
      have bad := noRotation (-1) (by norm_num)
        (fun t => by simp [sexticValue,one,three]; ring) (fun t => by simp [sexticSlope,one,three]; ring)
      norm_num at bad
    · by_contra! dead
      obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3
      have cube := hu.pow_eq_one
      have bad := noRotation u (hu.ne_zero (by decide)) (fun t => by
        simp only [sexticValue,one,dead.1,dead.2,zero_mul,add_zero,mul_pow,show u^6=(u^3)^2 by ring,cube,one_pow,one_mul])
        (fun t => by
          simp only [sexticSlope,one,dead.1,dead.2,mul_zero,zero_mul,add_zero,mul_pow]
          calc
            _ = 6*((u^3)^2)*t^5+3*c 3*u^3*t^2 := by ring
            _ = _ := by rw [cube]; ring)
      exact hu.ne_one (by decide) bad
  · exact Or.inl one

end
end SquareFreeQuintic
