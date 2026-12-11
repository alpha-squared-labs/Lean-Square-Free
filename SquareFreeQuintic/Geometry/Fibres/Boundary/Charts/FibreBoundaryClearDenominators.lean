/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.FractionRing

/-! Clearing base denominators for an incidence ideal over a function field. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- A relation on the generic fibre of an affine polynomial family
is already a relation on the original family after multiplication
by a nonzero base function. The ideal includes all base equations. -/
theorem fibreBoundaryClearBaseDenominators {R A F σ : Type} [CommRing R] [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] (c : R →+* A) (onto : Function.Surjective c)
    (I : Ideal (MvPolynomial σ R)) (base : (RingHom.ker c).map C ≤ I) (p : MvPolynomial σ R) :
    let g := MvPolynomial.map ((algebraMap A F).comp c) (σ := σ)
    g p ∈ I.map g ↔ ∃ b : R,c b≠0 ∧ C b*p∈I := by
  intro g
  let u := MvPolynomial.map c (σ := σ)
  let j := algebraMap (MvPolynomial σ A) (MvPolynomial σ F)
  let M := (nonZeroDivisors A).map (C (σ := σ))
  have comp : g=j.comp u := by
    exact RingHom.ext fun f => (MvPolynomial.map_map c (algebraMap A F) f).symm
  rw [comp,←Ideal.map_map,RingHom.comp_apply]
  change j (u p)∈(I.map u).map j ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff M]
  have ker : RingHom.ker u ≤ I := by
    exact (MvPolynomial.ker_map c).le.trans base
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hp⟩
    obtain ⟨b,rfl⟩ := onto a
    refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp ha,?_⟩
    have image : u (C b*p)∈I.map u := by simpa only [map_mul,u,map_C] using hp
    have inside : C b*p ∈ (I.map u).comap u := image
    rwa [Ideal.comap_map_of_surjective u (MvPolynomial.map_surjective c onto),←RingHom.ker_eq_comap_bot,sup_eq_left.mpr ker] at inside
  · rintro ⟨b,hb,hp⟩
    refine ⟨C (c b),⟨c b,mem_nonZeroDivisors_iff_ne_zero.mpr hb,rfl⟩,?_⟩
    simpa only [u,map_mul,map_C] using Ideal.mem_map_of_mem u hp

end
end SquareFreeQuintic
