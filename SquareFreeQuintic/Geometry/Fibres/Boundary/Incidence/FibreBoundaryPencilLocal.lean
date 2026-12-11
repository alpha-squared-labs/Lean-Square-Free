/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryCutSaturation
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Local lengths in the generic fibre of a coordinate hyperplane pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule

noncomputable section

private theorem finitePencilLengths (F A : Type) [Field F] [CommRing A] [Algebra F A]
    [Module.Finite F A] (pts : Finset (PrimeSpectrum A)) :
    (∑ p ∈ pts, Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) ≤
      (Module.finrank F A : ℕ∞) := by
  classical
  let : IsArtinianRing A := isArtinian_of_tower F inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  let B (p : PrimeSpectrum A) := Localization.AtPrime p.asIdeal
  have localBound (p : PrimeSpectrum A) : Module.length (B p) (B p) ≤ (Module.finrank F (B p) : ℕ∞) := by
    have : Module.Finite F (B p) := Module.Finite.of_surjective (Algebra.algHom F A (B p)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (B p))
    rw [←Module.length_eq_finrank,←WithBot.coe_le_coe,Module.coe_length,Module.coe_length]
    exact Order.krullDim_le_of_orderEmbedding (Submodule.restrictScalarsEmbedding F (B p) (B p))
  calc
    _ ≤ ∑ p ∈ pts, (Module.finrank F (B p) : ℕ∞) := Finset.sum_le_sum fun p _ => localBound p
    _ ≤ ∑ p : PrimeSpectrum A, (Module.finrank F (B p) : ℕ∞) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact bot_le)
    _ = _ := by rw [←Nat.cast_sum,IsArtinianRing.finrank_eq_sum_primeSpectrum A F]

private theorem ringIsoLength {A B : Type} [CommRing A] [CommRing B] (E : A ≃+* B) :
    Module.length A A = Module.length B B := by
  calc
    _ = Order.coheight (⊥ : Ideal A) := Module.length_eq_coheight A A
    _ = Order.coheight ((⊥ : Ideal B).comap E.toRingHom) :=
      congrArg Order.coheight (Ideal.comap_bot_of_injective E.toRingHom E.injective).symm
    _ = Order.coheight (⊥ : Ideal B) := Ideal.coheight_comap_of_surjective E.toRingHom E.surjective _
    _ = _ := (Module.length_eq_coheight B B).symm

/-- Distinct primes disjoint from the pencil denominators retain their
original local rings in the generic fibre. Their lengths have sum at
most the dimension over the generic field, with arbitrary residue degrees. -/
theorem fibreBoundaryPencilLocalSum {H : Type} [CommRing H] (M : Submonoid H)
    (F : Type) [Field F] [Algebra F (Localization M)] [Module.Finite F (Localization M)]
    (pts : Finset (PrimeSpectrum H)) (live : ∀ p ∈ pts, Disjoint (M : Set H) (p.asIdeal : Set H)) :
    (∑ p ∈ pts, Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) ≤
      (Module.finrank F (Localization M) : ℕ∞) := by
  classical
  let G := Localization M
  let f := algebraMap H G
  let g (p : pts) : PrimeSpectrum G := ⟨p.val.asIdeal.map f,
    IsLocalization.isPrime_of_isPrime_disjoint M G p.val.asIdeal p.val.isPrime (live p.val p.property)⟩
  have contracts (p : pts) : (g p).asIdeal.comap f = p.val.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint M G p.val.isPrime (live p.val p.property)
  have sep : Function.Injective g := by
    intro p q eqn
    apply Subtype.ext
    apply PrimeSpectrum.ext
    rw [←contracts p,←contracts q,eqn]
  let emb : pts ↪ PrimeSpectrum G := ⟨g,sep⟩
  let lenH (p : PrimeSpectrum H) := Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)
  let lenG (p : PrimeSpectrum G) := Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)
  have localEq (p : pts) : lenH p.val = lenG (g p) := by
    have pr : (g p).asIdeal.IsPrime := (g p).isPrime
    let L := Localization.AtPrime (g p).asIdeal
    let r := PrimeSpectrum.comap f (g p)
    have same : p.val = r := PrimeSpectrum.ext (contracts p).symm
    refine (congrArg lenH same).trans ?_
    let E := (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M (g p).asIdeal).toRingEquiv
    exact ringIsoLength E
  calc
    _ = ∑ p : pts, lenH p.val := (Finset.sum_attach pts lenH).symm
    _ = ∑ p : pts, lenG (g p) := Finset.sum_congr rfl fun p _ => localEq p
    _ = ∑ q ∈ Finset.univ.map emb, lenG q := by rw [Finset.sum_map]; rfl
    _ ≤ _ := finitePencilLengths F G (Finset.univ.map emb)

end
end SquareFreeQuintic
