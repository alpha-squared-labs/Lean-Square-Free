/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneProperSections
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open IsLocalRing
noncomputable section

/-- Over an algebraically closed field, the dimension of a finite
intersection algebra is the sum of its actual local scheme lengths.
Nilpotent elements and points of multiplicity greater than one are included. -/
theorem planeIntersectionDegreeSum (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Module.Finite k A] : ∃ pts : Finset (PrimeSpectrum A), (∀ p, p ∈ pts) ∧
      (Module.finrank k A : ℕ∞) = ∑ p ∈ pts, Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) := by
  classical
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  let B (p : PrimeSpectrum A) := Localization.AtPrime p.asIdeal
  let iso := PrimeSpectrum.toPiLocalizationEquiv A
  have onto (p : PrimeSpectrum A) : Function.Surjective (algebraMap A (B p)) := by
    intro t
    obtain ⟨x,eqn⟩ := iso.surjective (Pi.single p t)
    exact ⟨x,by simpa [iso] using congrFun eqn p⟩
  have finite (p : PrimeSpectrum A) : Module.Finite k (B p) :=
    Module.Finite.of_surjective (Algebra.linearMap A (B p) |>.restrictScalars k) (onto p)
  have degree (p : PrimeSpectrum A) : Module.length k (B p) = Module.length (B p) (B p) := by
    let _ := finite p
    let F := ResidueField (B p)
    have alg : Function.Bijective (algebraMap k F) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    have sur : Function.Surjective (algebraMap (ResidueField k) F) := by
      intro y
      obtain ⟨c,rfl⟩ := alg.surjective y
      exact ⟨algebraMap k (ResidueField k) c,by rw [← IsScalarTower.algebraMap_apply]⟩
    let e := AlgEquiv.ofBijective (Algebra.ofId (ResidueField k) F) ⟨(algebraMap (ResidueField k) F).injective,sur⟩
    have residue : Module.length (ResidueField k) F = 1 := e.toLinearEquiv.length_eq.symm.trans (Module.length_eq_one _ _)
    rw [IsLocalRing.length_restrictScalars k (B p) (B p),residue,mul_one]
  refine ⟨Finset.univ,fun _ => Finset.mem_univ _,?_⟩
  rw [← Module.length_eq_finrank]
  calc
    Module.length k A = Module.length k ((p : PrimeSpectrum A) → B p) :=
      (iso.toLinearEquiv.restrictScalars k).length_eq
    _ = ∑ p, Module.length k (B p) := Module.length_pi_of_fintype k B
    _ = _ := Finset.sum_congr rfl fun p _ => degree p

/-- Length in the finite intersection algebra can be computed in the
original local ring for an arbitrary ideal, including a power of the base ideal. -/
theorem planeLocalizedIdealLength {R : Type*} [CommRing R] (I : Ideal R) (p : PrimeSpectrum (R ⧸ I)) :
    let J := p.asIdeal.comap (Ideal.Quotient.mk I)
    let S := Localization.AtPrime J
    Module.length S (S ⧸ I.map (algebraMap R S)) =
      Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal) := by
  intro J S
  let q := Ideal.Quotient.mk I
  let B := Localization.AtPrime p.asIdeal
  let res := Localization.localRingHom J p.asIdeal q rfl
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have onto : Function.Surjective res := RingHom.surjective_localRingHom_of_surjective q sur p.asIdeal
  have denom : Submonoid.map q J.primeCompl = p.asIdeal.primeCompl :=
    Submonoid.map_comap_eq_of_surjective sur p.asIdeal.primeCompl
  have ident : RingHom.ker q=I := by ext x; exact Ideal.Quotient.eq_zero_iff_mem
  have kernel : RingHom.ker res=I.map (algebraMap R S) := by
    exact (IsLocalization.ker_map B q denom).trans (congrArg (Ideal.map (algebraMap R S)) ident)
  rw [Module.length_quotient,←kernel,RingHom.ker_eq_comap_bot,Ideal.coheight_comap_of_surjective res onto]
  exact (Module.length_eq_coheight (R := B) (M := B)).symm

/-- Localizing the intersection algebra at a point gives length
i(f,g) computed in the ambient plane local ring at the same point. -/
theorem planeLocalizedPairLength {R : Type*} [CommRing R] (f g : R)
    (p : PrimeSpectrum (R ⧸ Ideal.span ({f,g} : Set R))) :
    let I := Ideal.span ({f,g} : Set R)
    let J := p.asIdeal.comap (Ideal.Quotient.mk I)
    let S := Localization.AtPrime J
    planeLocalIntersection (algebraMap R S f) (algebraMap R S g) =
      Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal) := by
  intro I J S
  have eqn : I.map (algebraMap R S) = Ideal.span {algebraMap R S f,algebraMap R S g} := by
    simp only [I,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  unfold planeLocalIntersection
  rw [←eqn]
  exact planeLocalizedIdealLength I p

/-- For any finite-dimensional plane intersection quotient over an
algebraically closed field, its dimension counts the full intersection
with local multiplicities in the original coordinate ring. -/
theorem planeAffinePairDegreeSum {k R : Type*} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    (f g : R) [Module.Finite k (R ⧸ Ideal.span ({f,g} : Set R))] :
    let I := Ideal.span ({f,g} : Set R)
    let A := R ⧸ I
    ∃ pts : Finset (PrimeSpectrum A), (∀ p, p ∈ pts) ∧
      (Module.finrank k A : ℕ∞) = ∑ p ∈ pts,
        let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk I))
        planeLocalIntersection (algebraMap R S f) (algebraMap R S g) := by
  intro I A
  obtain ⟨pts,cover,degree⟩ := planeIntersectionDegreeSum k A
  exact ⟨pts,cover,degree.trans (Finset.sum_congr rfl fun p _ => (planeLocalizedPairLength f g p).symm)⟩


end
end SquareFreeQuintic
