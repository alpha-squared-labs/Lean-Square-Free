/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Pencils.CurvePencilMultiplicity
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreAffineNormalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RingHom.Surjective
import TauCeti.RingTheory.Localization.Integral
import Mathlib.Tactic

/-! Applying the local pencil comparison to the height-one primes of an actual section. -/

@[expose] public section
namespace SquareFreeQuintic

open Ideal IsLocalRing
noncomputable section

/-- Quotienting by the branch equations before localizing preserves the
ambient prime's section length whenever the section contains those equations. -/
theorem coneLocalQuotientLengthLift {A : Type*} [CommRing A] (I J : Ideal A)
    (p : PrimeSpectrum (A ⧸ I)) (le : I ≤ J) :
    let q := Ideal.Quotient.mk I
    coneLocalQuotientLength J (PrimeSpectrum.comap q p) = coneLocalQuotientLength (J.map q) p := by
  intro q
  let P := p.asIdeal.comap q
  let R := Localization.AtPrime P
  let S := Localization.AtPrime p.asIdeal
  let f := Localization.localRingHom P p.asIdeal q rfl
  let r := algebraMap A R
  let s := algebraMap (A ⧸ I) S
  have sur : Function.Surjective f :=
    RingHom.surjective_localRingHom_of_surjective q Ideal.Quotient.mk_surjective p.asIdeal
  have ker : RingHom.ker f = I.map r := by
    have denom : Submonoid.map q P.primeCompl = p.asIdeal.primeCompl :=
      Submonoid.map_comap_eq_of_surjective Ideal.Quotient.mk_surjective p.asIdeal.primeCompl
    have eq : RingHom.ker f = (RingHom.ker q).map r := IsLocalization.ker_map S q denom
    rw [eq,Ideal.mk_ker]
  have comparison : (J.map r).map f = (J.map q).map s := by
    rw [Ideal.map_map,Ideal.map_map]
    congr 1
    exact RingHom.ext (Localization.localRingHom_to_map P p.asIdeal q rfl)
  change Module.length R (R ⧸ J.map r) = Module.length S (S ⧸ (J.map q).map s)
  rw [Module.length_quotient,Module.length_quotient,←comparison,←Ideal.coheight_comap_of_surjective f sur,
    Ideal.comap_map_of_surjective f sur,←RingHom.ker_eq_comap_bot,ker,
    sup_eq_left.mpr (Ideal.map_mono le)]

/-- A section missing the chosen prime has zero length there. -/
theorem coneLocalQuotientLengthOfNotLe {A : Type*} [CommRing A] (J : Ideal A)
    (p : PrimeSpectrum A) (off : ¬J ≤ p.asIdeal) : coneLocalQuotientLength J p = 0 := by
  dsimp only [coneLocalQuotientLength]
  rw [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime p.asIdeal) off]
  simp [Module.length_eq_zero]

/-- Membership in a localized ideal descends through the localized
quotient map. Both localizations are taken at the same point of the branch. -/
theorem coneLocalIdealMemberQuotient {A : Type*} [CommRing A] (I J : Ideal A)
    (p : PrimeSpectrum (A ⧸ I)) (x : A) :
    let q := Ideal.Quotient.mk I
    let P := (PrimeSpectrum.comap q p).asIdeal
    let f := algebraMap A (Localization.AtPrime P)
    let g := algebraMap (A ⧸ I) (Localization.AtPrime p.asIdeal)
    f x ∈ J.map f → g (q x) ∈ (J.map q).map g := by
  intro q P f g h
  let r := Localization.localRingHom P p.asIdeal q rfl
  have eq : r.comp f = g.comp q := RingHom.ext (Localization.localRingHom_to_map P p.asIdeal q rfl)
  have mem := Ideal.mem_map_of_mem r h
  rw [Ideal.map_map,eq,←Ideal.map_map] at mem
  exact (DFunLike.congr_fun eq x) ▸ mem

private theorem primeHeightOneMinimum {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {p : Ideal A} [p.IsPrime] (height : p.height ≤ 1) {u : A} (hu : u ≠ 0) (mem : u ∈ p) :
    p ∈ (Ideal.span {u}).minimalPrimes := by
  refine ⟨⟨inferInstance,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)⟩,?_⟩
  rintro q ⟨prime,hq⟩ below
  let _ := prime
  have nonzero : q ≠ ⊥ := fun e => hu (by
    have mem := hq (Ideal.mem_span_singleton_self u)
    rwa [e,Ideal.mem_bot] at mem)
  have positive : 1 ≤ q.height :=
    Order.one_le_iff_pos.mpr (pos_of_ne_zero (Ideal.height_eq_zero_iff_eq_bot.not.mpr nonzero))
  exact (Ideal.eq_of_le_of_height_le q below (height.trans positive)).ge

/-- A height-one prime of an integral branch remains a minimal component of
every nonzero principal section vanishing there. -/
theorem principalSectionCommonPrime {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {x y : A} {p : Ideal A} (first : p ∈ (Ideal.span {x}).minimalPrimes)
    (nonzero : y ≠ 0) (mem : y ∈ p) : p ∈ (Ideal.span {y}).minimalPrimes := by
  let _ := first.isPrime
  exact primeHeightOneMinimum
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ first) nonzero mem

/-- The principal equation in the branch coordinate ring is the image of
the full ideal of the section. -/
theorem principalSectionMapQuotient {A : Type*} [CommRing A] (I : Ideal A) (x : A) :
    (I ⊔ Ideal.span {x}).map (Ideal.Quotient.mk I) = Ideal.span {Ideal.Quotient.mk I x} := by
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,
    show I.map (Ideal.Quotient.mk I) = ⊥ by
      rw [Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker],bot_sup_eq]

/-- The minimal components of the cut can equally be read on the ambient
cone or on the coordinate ring of the branch. -/
theorem principalSectionMinimalPrimeQuotient {A : Type*} [CommRing A] (I p : Ideal A) (x : A)
    (le : I ≤ p) :
    p ∈ (I ⊔ Ideal.span {x}).minimalPrimes ↔
      p.map (Ideal.Quotient.mk I) ∈ (Ideal.span {Ideal.Quotient.mk I x}).minimalPrimes := by
  let q := Ideal.Quotient.mk I
  let J := I ⊔ Ideal.span {x}
  have surf : RingHom.ker q = I := Ideal.mk_ker
  have map := principalSectionMapQuotient I x
  have mapPrime := Ideal.minimalPrimes_map_of_surjective (f := q) Ideal.Quotient.mk_surjective J
  rw [sup_eq_left.mpr (surf.trans_le le_sup_left),map] at mapPrime
  change _ ↔ _
  rw [mapPrime]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨P,hP,eq⟩
  have src := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective P
  have dest := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective p
  rw [←RingHom.ker_eq_comap_bot,surf,sup_eq_left.mpr (le_sup_left.trans hP.le)] at src
  rw [←RingHom.ker_eq_comap_bot,surf,sup_eq_left.mpr le] at dest
  have same : P = p := src.symm.trans ((congrArg (Ideal.comap q) eq).trans dest)
  exact same ▸ hP

/-- Minimal curves of two different sections are identified by the actual
prime on the branch, even when the ambient equations have high codimension. -/
theorem conePrincipalSectionCommonPrime {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [I.IsPrime] {p : Ideal A} {x y : A}
    (hx : p ∈ (I ⊔ Ideal.span {x}).minimalPrimes) (hy : y ∉ I) (mem : y ∈ p) :
    p ∈ (I ⊔ Ideal.span {y}).minimalPrimes := by
  have le : I ≤ p := le_sup_left.trans hx.le
  have first := (principalSectionMinimalPrimeQuotient I p x le).mp hx
  exact (principalSectionMinimalPrimeQuotient I p y le).mpr
    (principalSectionCommonPrime first (fun h => hy (Ideal.Quotient.eq_zero_iff_mem.mp h))
      (Ideal.mem_map_of_mem _ mem))

/-- At any minimal prime of a principal cut on a finite type domain,
a general scalar member of a contained pencil minimizes the original
local colength. The finite exceptional set belongs to that actual prime. -/
theorem finiteTypeCurvePencilColengthOffFinite {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {x : A} (p : PrimeSpectrum A)
    (first : p.asIdeal ∈ (Ideal.span {x}).minimalPrimes) (a b : A) (ha : a ≠ 0) (am : a ∈ p.asIdeal) :
    ∃ bad : Set k, bad.Finite ∧ ∀ t ∉ bad, let f := a-algebraMap k A t*b
      let r := algebraMap A (Localization.AtPrime p.asIdeal)
      ∀ g : A, r g ∈ Ideal.span {r a,r b} → g ≠ 0 →
        coneLocalQuotientLength (Ideal.span {f}) p ≤ coneLocalQuotientLength (Ideal.span {g}) p := by
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let R := Localization.AtPrime p.asIdeal
  let K := FractionRing A
  let r := algebraMap A R
  let _ : IsFractionRing R K :=
    inferInstanceAs (IsFractionRing (Localization.AtPrime p.asIdeal) (FractionRing A))
  let _ : Module.Finite A (integralClosure A K) := fibreCentreAffineNormalizationFinite k A K
  let _ : Module.Finite R (integralClosure R K) :=
    TauCeti.finite_integralClosure_of_isLocalization p.asIdeal.primeCompl R K
  let _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal R]
    exact WithBot.coe_le_coe.mpr (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ first))
  let _ : Ring.DimensionLEOne R := ⟨fun hp h => h.isMaximal_of_ne_bot hp⟩
  have inj : Function.Injective r := IsLocalization.injective R p.asIdeal.primeCompl_le_nonZeroDivisors
  have max : r a ∈ maximalIdeal R := by
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal R]
    exact Ideal.mem_map_of_mem r am
  obtain ⟨bad,fin,order⟩ := curvePencilColengthOffFinite (k := k) (K := K)
    (r a) (r b) ((map_ne_zero_iff r inj).mpr ha) max
  refine ⟨bad,fin,fun t ht => ?_⟩
  dsimp only
  intro g hg hgn
  have cmp := (order t ht).2 (r g) hg ((map_ne_zero_iff r inj).mpr hgn)
  dsimp only [coneLocalQuotientLength]
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton,map_sub,map_mul,
    ←IsScalarTower.algebraMap_apply k A R]
  exact cmp

end
end SquareFreeQuintic
