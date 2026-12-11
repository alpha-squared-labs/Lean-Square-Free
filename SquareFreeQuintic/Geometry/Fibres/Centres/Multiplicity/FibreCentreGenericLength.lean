/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreTransverseJet
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryPivotWeights
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryPencilLocal
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSpecialization
import Mathlib.RingTheory.Localization.BaseChange
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic

/-! From the local length at a generic coordinate
line to the specialized normal jet algebra. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial TensorProduct Filter
open scoped Topology
noncomputable section

/-- The length localized at a point above the generic parameter does not
exceed the dimension of the whole generic fibre of a finite section. -/
theorem fibreCentreGenericColength {R A F : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    [Field F] [Algebra R F] [IsFractionRing R F] (J : Ideal A) [Module.Finite R (A ⧸ J)]
    (p : PrimeSpectrum A) (contains : J≤p.asIdeal) (live : ∀ c : R,c≠0 → algebraMap R A c∉p.asIdeal) :
    coneLocalQuotientLength J p ≤ (Module.finrank F (F ⊗[R] (A ⧸ J)):ℕ∞) := by
  classical
  let H := A ⧸ J
  let G := F ⊗[R] H
  let M := Algebra.algebraMapSubmonoid H (nonZeroDivisors R)
  let : Algebra H G := Algebra.TensorProduct.rightAlgebra
  let E := Localization.algEquiv M G
  let : Algebra F (Localization M) := (E.symm.toRingHom.comp (algebraMap F G)).toAlgebra
  let Φ : Localization M ≃ₐ[F] G := AlgEquiv.ofCommutes E.toRingEquiv (fun c => E.apply_symm_apply _)
  let : Module.Finite F (Localization M) := Module.Finite.equiv Φ.symm.toLinearEquiv
  let spec := J.primeSpectrumQuotientOrderIsoZeroLocus
  let v := spec.symm ⟨p,contains⟩
  have back : PrimeSpectrum.comap (Ideal.Quotient.mk J) v = p := congrArg Subtype.val (spec.apply_symm_apply ⟨p,contains⟩)
  have disj : Disjoint (M : Set H) (v.asIdeal : Set H) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨c,hc,rfl⟩ mem
    apply live c (nonZeroDivisors.ne_zero hc)
    rw [←back]
    exact mem
  have bound := fibreBoundaryPencilLocalSum M F {v} (by simpa using disj)
  have loc := planeLocalizedIdealLength J v
  change coneLocalQuotientLength J (PrimeSpectrum.comap (Ideal.Quotient.mk J) v)=_ at loc
  rw [back] at loc
  rw [loc,←Φ.toLinearEquiv.finrank_eq]
  simpa using bound

/-- The ambient localized length at the generic normal origin is bounded
by the truncated algebra after extension to the line function field. -/
theorem fibreCentreGenericJetLength {R F : Type} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (r : ℕ) (I : Ideal (MvPolynomial (Fin r) R))
    (p : PrimeSpectrum (MvPolynomial (Fin r) R)) (origin : p.asIdeal=fibreCentreOrigin r R)
    (contains : I≤p.asIdeal) (n : ℕ) (pos : 0<n) :
    coneLocalQuotientLength (I ⊔ fibreCentreOrigin r R^n) p ≤ (Module.finrank F (MvPolynomial (Fin r) F ⧸
      (I.map (MvPolynomial.map (algebraMap R F)) ⊔ fibreCentreOrigin r F^n)):ℕ∞) := by
  let J := I ⊔ fibreCentreOrigin r R^n
  let : Module.Finite R (MvPolynomial (Fin r) R ⧸ J) := fibreCentreFiniteJet I n
  have le : J≤p.asIdeal := sup_le contains (by rw [origin]; exact Ideal.pow_le_self pos.ne')
  have constants : ∀ c : R,c≠0 → algebraMap R (MvPolynomial (Fin r) R) c∉p.asIdeal := by
    intro c hc mem
    have zero : fibreCentreOrigin r R ≤ RingHom.ker (constantCoeff (σ := Fin r) (R := R)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      simp [RingHom.mem_ker]
    apply hc
    have z := zero (origin ▸ mem)
    change constantCoeff (C c : MvPolynomial (Fin r) R)=0 at z
    simpa using z
  have bound := fibreCentreGenericColength (F := F) J p le constants
  have eqn := (J.tensorQuotientMvPolynomialEquiv (B := F)).toLinearEquiv.finrank_eq
  rw [eqn] at bound
  change _ ≤ (Module.finrank F (MvPolynomial (Fin r) F ⧸ J.map (MvPolynomial.map (algebraMap R F))):ℕ∞) at bound
  rwa [show J=I ⊔ fibreCentreOrigin r R^n from rfl,jetBaseChange (S := F) I n] at bound


private def quotientLength (S : Type) [CommRing S] (J : Ideal S) := Module.length S (S ⧸ J)

private theorem primePowerWeight {A : Type} [CommRing A] (p : PrimeSpectrum A) (m : ℕ)
    (weight : fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 1 m) :
    Tendsto (fun n : ℕ => ((coneLocalQuotientLength (p.asIdeal^n) p).toNat:ℝ)/(n:ℝ))
      atTop (𝓝 (m:ℝ)) := by
  have mapped (n : ℕ) := (Ideal.map_pow (algebraMap A (Localization.AtPrime p.asIdeal)) p.asIdeal n).trans
    (congrArg (fun J : Ideal (Localization.AtPrime p.asIdeal) => J^n)
      (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal (Localization.AtPrime p.asIdeal)))
  have w : Tendsto (fun n : ℕ =>
      ((quotientLength _ (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)^n)).toNat:ℝ)/(n:ℝ))
      atTop (𝓝 (m:ℝ)) := by
    simpa only [quotientLength, fibreBoundaryLocalSamuelWeight, Nat.factorial_one, Nat.cast_one, pow_one,
      div_one] using weight
  apply w.congr
  intro n
  exact congrArg (fun J : Ideal (Localization.AtPrime p.asIdeal) =>
    ((quotientLength _ J).toNat:ℝ)/(n:ℝ)) (mapped n).symm

/-- A one-dimensional Samuel weight in the quotient local ring at the
generic line gives a lower bound at every specialized point for the jets
of a transverse plane section. The coefficient parameter cuts one plane
equation, and `L` cuts the second plane equation through that point. -/
theorem fibreCentreLineSliceMultiplicity {R F K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field K] [Algebra R K] {r : ℕ}
    (I : Ideal (MvPolynomial (Fin r) R)) (p : PrimeSpectrum (MvPolynomial (Fin r) R ⧸ I))
    (origin : p.asIdeal.comap (Ideal.Quotient.mk I)=fibreCentreOrigin r R) (m : ℕ)
    (weight : fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 1 m)
    (L : MvPolynomial (Fin r) K) (through : L∈fibreCentreOrigin r K) :
    ∀ᶠ n : ℕ in atTop, m ≤ Module.finrank K (MvPolynomial (Fin r) K ⧸
      ((I.map (MvPolynomial.map (algebraMap R K)) ⊔ fibreCentreOrigin r K^n) ⊔ Ideal.span {L})) := by
  let q := Ideal.Quotient.mk I
  let raw := PrimeSpectrum.comap q p
  have contains : I≤raw.asIdeal := by
    intro x hx
    change Ideal.Quotient.mk I x∈p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact p.asIdeal.zero_mem
  have same (n : ℕ) : coneLocalQuotientLength (I ⊔ fibreCentreOrigin r R^n) raw =
      coneLocalQuotientLength (p.asIdeal^n) p := by
    have comp := fibreBoundaryQuotientLocalLength q Ideal.Quotient.mk_surjective p (fibreCentreOrigin r R^n)
    have ker : RingHom.ker q = I := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
    have pp : (fibreCentreOrigin r R).map q = p.asIdeal := by
      rw [←origin]; exact Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _
    rw [ker,Ideal.map_pow,pp] at comp
    exact comp
  have loc := primePowerWeight p m weight
  apply fibreCentreSpecializedSliceLower (F := F) I L through m
  filter_upwards [loc.eventually (lt_mem_nhds (show (m:ℝ)-1 < m by linarith)),eventually_gt_atTop (0:ℕ)] with n hn pos
  have bound := fibreCentreGenericJetLength (F := F) r I raw origin contains n pos
  rw [same n] at bound
  apply lt_of_lt_of_le hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast ENat.toNat_le_toNat bound (by simp)

end
end SquareFreeQuintic
