/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowers
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

theorem planePairRelPrimeAtPrime {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    (P : Ideal R) [P.IsPrime] {f g : R} (fn : f ≠ 0) (rel : IsRelPrime f g) :
    let S := Localization.AtPrime P
    IsRelPrime (algebraMap R S f) (algebraMap R S g) := by
  intro S
  let φ := IsLocalization.toLocalizationMap P.primeCompl S
  have cancel (x : S) (div : φ f ∣ φ g*x) : φ f ∣ x := by
    obtain ⟨⟨a,s⟩,clear⟩ := φ.surj x
    have lifted : φ f ∣ φ (g*a) := by
      rw [map_mul,← clear,← mul_assoc]
      exact dvd_mul_of_dvd_left div _
    obtain ⟨t,ht,div⟩ := φ.map_dvd_map.mp lifted
    rw [mul_left_comm] at div
    have num : φ f ∣ φ a := φ.map_dvd_map.mpr ⟨t,ht,rel.dvd_of_dvd_mul_left div⟩
    exact (φ.map_units s).dvd_mul_right.mp (clear ▸ num)
  have live : φ f ≠ 0 := fun h => fn (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
    (by change φ f = φ 0; simpa only [map_zero] using h))
  change IsRelPrime (φ f) (φ g)
  rintro c ⟨a,fa⟩ ⟨b,gb⟩
  have divides : φ f ∣ φ g*a := ⟨b,by rw [fa,gb]; ring⟩
  obtain ⟨t,atop⟩ := cancel a divides
  exact IsUnit.of_mul_eq_one t ((mul_eq_left₀ live).mp (by
    calc φ f*(c*t) = c*(φ f*t) := by ring
         _ = φ f := by rw [← atop,← fa]))

/-- Given two affine sections generating the actual localized base ideal,
its powers have the same triangular length factor at every point. -/
theorem planeLocalizedBasePowerLength {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (P : Ideal R) [P.IsPrime] (f g : R) (proper : IsRelPrime f g)
    (I : Ideal (Localization.AtPrime P))
    (generate : Ideal.span {algebraMap _ (Localization.AtPrime P) f,algebraMap _ (Localization.AtPrime P) g}=I)
    (s : ℕ) : let S := Localization.AtPrime P
    Module.length S (S ⧸ I^s)=(s+1).choose 2 • Module.length S (S ⧸ I) := by
  intro S
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
  have cop : IsRelPrime (algebraMap R S f) (algebraMap R S g) := by
    by_cases nz : f=0
    · have ug : IsUnit g := proper (nz ▸ dvd_zero _) dvd_rfl
      intro c _ dv
      exact isUnit_of_dvd_unit dv (ug.map (algebraMap R S))
    · exact planePairRelPrimeAtPrime P nz proper
  rw [←generate]
  exact planeBasePowerLength _ _ cop s

end
end SquareFreeQuintic
