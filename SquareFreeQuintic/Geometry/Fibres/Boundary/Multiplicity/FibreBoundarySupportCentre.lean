/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVariablePowers
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localizing the full parameter quotients at a supported coordinate. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IsLocalRing
noncomputable section

/-- The closed point over the local base at which the support coordinate
vanishes. Its residue field is that of the base. -/
def fibreBoundarySupportCentre (R : Type) [CommRing R] [IsLocalRing R] : Ideal R[X] :=
  RingHom.ker ((residue R).comp constantCoeff)

instance fibreBoundarySupportCentre_isMaximal {R : Type} [CommRing R] [IsLocalRing R] : (fibreBoundarySupportCentre R).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (residue_surjective.comp fun x => ⟨C x,by simp⟩)

private theorem centreCriterion {R : Type} [CommRing R] [IsLocalRing R] (p : R[X]) :
    p ∈ fibreBoundarySupportCentre R ↔ p.coeff 0 ∈ maximalIdeal R :=
  residue_eq_zero_iff _

instance fibreBoundarySupportCentre_localMap {R : Type} [CommRing R] [IsLocalRing R] :
    IsLocalHom (algebraMap R (Localization.AtPrime (fibreBoundarySupportCentre R))) := by
  let P := fibreBoundarySupportCentre R
  let S := Localization.AtPrime P
  let j := algebraMap R[X] S
  constructor
  intro r hr
  have unit : IsUnit (j (C r)) := hr
  rw [IsLocalization.AtPrime.isUnit_to_map_iff S P] at unit
  simpa [P,centreCriterion,IsLocalRing.mem_maximalIdeal] using unit

/-- If the support coordinate is nilpotent in the quotient, localization
at its closed point preserves the full length, counted over the localized
ring on one side and over the original base on the other. -/
theorem fibreBoundarySupportCentreLength {R : Type} [CommRing R] [IsLocalRing R] (L : Ideal R[X])
    (nil : IsNilpotent (Ideal.Quotient.mk L X)) :
    let P := fibreBoundarySupportCentre R
    let S := Localization.AtPrime P
    Module.length S (S ⧸ L.map (algebraMap R[X] S)) = Module.length R (R[X] ⧸ L) := by
  intro P S
  let j := algebraMap R[X] S
  let q := Ideal.Quotient.mkₐ R L
  have residueOnto : Function.Surjective (algebraMap (ResidueField R) (ResidueField S)) := by
    let e := IsLocalization.AtPrime.equivQuotMaximalIdeal P S
    intro z
    obtain ⟨w,hw⟩ := e.surjective z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨residue R (p.coeff 0),?_⟩
    rw [ResidueField.algebraMap_residue,←hw]
    change e (Ideal.Quotient.mk P (C (p.coeff 0))) = e (Ideal.Quotient.mk P p)
    congr 1
    apply Ideal.Quotient.eq.mpr
    rw [centreCriterion]
    simp
  have residueDegree : Module.length (ResidueField R) (ResidueField S) = 1 := by
    rw [Module.length_eq_of_surjective (M := ResidueField S) residueOnto]
    exact Module.length_eq_one _ _
  let T := L.map j
  have restrict := IsLocalRing.length_restrictScalars R S (S ⧸ T)
  rw [residueDegree,mul_one] at restrict
  let M := Algebra.algebraMapSubmonoid (R[X] ⧸ L) P.primeCompl
  have units : M ≤ IsUnit.submonoid (R[X] ⧸ L) := by
    rintro _ ⟨p,hp,rfl⟩
    have hc : IsUnit (p.coeff 0) := by
      have outside := (Ideal.mem_primeCompl_iff.mp hp)
      simpa [P,centreCriterion,IsLocalRing.mem_maximalIdeal] using outside
    have good : IsUnit (aeval (0 : R[X] ⧸ L) p) := by
      rw [←coeff_zero_eq_aeval_zero']
      exact hc.map _
    have all := isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub good (by rw [sub_zero]; exact nil : IsNilpotent (q X-0))
    have same : aeval (q X) = q := Polynomial.algHom_ext (aeval_X _)
    change IsUnit (q p)
    rwa [same] at all
  let e := IsLocalization.atUnits (R[X] ⧸ L) M (S := S ⧸ T) units
  let m := Ideal.quotientMapₐ T (Algebra.algHom R R[X] S) (I := L) Ideal.le_comap_map
  have bij : Function.Bijective m := e.toEquiv.bijective
  exact restrict.symm.trans (AlgEquiv.ofBijective m bij).toLinearEquiv.length_eq.symm

end
end SquareFreeQuintic
