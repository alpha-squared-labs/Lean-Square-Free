/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedLocal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

/-! Specialization of the dehomogenized local ring at a closed point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- A specialization of the affine chart extends to the local ring if
every polynomial nonzero at the marked point stays nonzero. -/
theorem fibreCentreProjectedLocalSpecialization {L : Type*} [Field L] [Algebra ℂ L]
    (S : Ideal A₄) (z : Fin 4 → ℂ)
    (on : S ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (f : A₄ →ₐ[ℂ] L) (vanishes : S ≤ RingHom.ker f.toRingHom)
    (live : ∀ F : A₄, aeval z F ≠ 0 → f F ≠ 0) :
    let M := fibreCentreClosedChartPoint S z on
    let R := Localization.AtPrime M.asIdeal
    ∃ g : R →ₐ[ℂ] L, ∀ F : A₄, g (algebraMap (A₄ ⧸ S) R (Ideal.Quotient.mk S F)) = f F := by
  intro M R
  let q := Ideal.Quotient.mkₐ ℂ S
  let v := Ideal.Quotient.liftₐ S f vanishes
  have units (x : M.asIdeal.primeCompl) : IsUnit (v x.val) := by
    obtain ⟨F,hF⟩ := Ideal.Quotient.mk_surjective x.val
    have nz : aeval z F ≠ 0 := fun h => x.property (hF ▸ (fibreCentreClosedChartPoint_mk S z on F).mpr h)
    rw [←hF]
    exact isUnit_iff_ne_zero.mpr (live F nz)
  let g := IsLocalization.lift (M := M.asIdeal.primeCompl) (S := R) (g := v.toRingHom) units
  have const (c : ℂ) : g (algebraMap ℂ R c) = algebraMap ℂ L c := by
    change g (algebraMap (A₄ ⧸ S) R (algebraMap ℂ (A₄ ⧸ S) c)) = _
    rw [show g (algebraMap (A₄ ⧸ S) R (algebraMap ℂ (A₄ ⧸ S) c)) =
      v (algebraMap ℂ (A₄ ⧸ S) c) from IsLocalization.lift_eq units _]
    exact v.commutes c
  let e : R →ₐ[ℂ] L := {toRingHom := g, commutes' := const}
  exact ⟨e,fun F => IsLocalization.lift_eq units (q F)⟩

end
end SquareFreeQuintic
