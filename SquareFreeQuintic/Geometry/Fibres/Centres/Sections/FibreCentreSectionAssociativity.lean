/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreAvoidLowerSections
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! Pointwise associativity for general parallel plane sections of a homogeneous surface scheme. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree Finset
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

private theorem sectionSumTop (I : Ideal A) (dim : affineDimension I=3) (T : Finset (PrimeSpectrum A))
    (top : ∀ p,p∈T ↔ I≤p.asIdeal ∧ affineDimension p.asIdeal=3)
    (L : List (PrimeSpectrum A)) (contains : ∀ p∈L,I≤p.asIdeal)
    (uncut : ∀ q,coneLocalQuotientLength I q=(L.map (fun p => coneLocalQuotientLength p.asIdeal q)).sum)
    (val : PrimeSpectrum A → ℕ∞) (low : ∀ p∈L,p∉T → val p=0) :
    (L.map val).sum=∑ p∈T,(coneLocalQuotientLength I p).toNat • val p := by
  classical
  have count (p : PrimeSpectrum A) (mem : p∈T) : coneLocalQuotientLength I p=(L.count p : ℕ∞) := by
    obtain ⟨sub,dp⟩ := (top p).mp mem
    exact (uncut p).trans (countLength L contains p (topMinimal dim sub dp))
  have sub : T⊆L.toFinset := by
    intro p hp
    rw [List.mem_toFinset,←List.count_pos_iff]
    have pos := localPositive p ((top p).mp hp).1
    rw [count p hp] at pos
    exact_mod_cast pos
  rw [Finset.sum_list_map_count]
  calc
    _ = ∑ p∈T,L.count p • val p := (sum_subset sub fun p hp out => by rw [low p (List.mem_toFinset.mp hp) out,smul_zero]).symm
    _ = _ := sum_congr rfl fun p hp => by rw [count p hp,ENat.toNat_natCast]

/-- Outside successive finite sets of intercepts, every local length of the
section is the sum of the corresponding component-section lengths with
coefficients equal to their original generic lengths. No transversality
or reducedness is imposed on the points of any component section. -/
theorem fibreCentreSectionAssociativity (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (dim : affineDimension I=3) (T : Finset (PrimeSpectrum A))
    (top : ∀ p,p∈T ↔ I≤p.asIdeal ∧ affineDimension p.asIdeal=3)
    (i : Fin r) (u v : A) (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) :
    ∀ᶠ a : ℂ in cofinite,∀ᶠ b : ℂ in cofinite,∀ q : PrimeSpectrum A,
      let cuts := [X i-1,u-C a,v-C b]
      coneLocalQuotientLength (fibreCentreCutIdeal I cuts) q=∑ p∈T,
        (coneLocalQuotientLength I p).toNat • coneLocalQuotientLength (fibreCentreCutIdeal p.asIdeal cuts) q := by
  classical
  obtain ⟨L,W,pr,_,graded,localSum⟩ := fibreCentreSectionPrimeFactors I hom
  let S := L.toFinset \ T
  have avoid (p) (hp : p∈S) := by
    have inL := List.mem_toFinset.mp (mem_sdiff.mp hp).1
    have bd := (fibreCentreQuotientDimension (pr p inL).1).trans dim.le
    have small : affineDimension p.asIdeal<3 := lt_of_le_of_ne bd (fun eqn =>
      (mem_sdiff.mp hp).2 ((top p).mpr ⟨(pr p inL).1,eqn⟩))
    exact fibreCentreAvoidLowerSections p (pr p inL).2 small i u v hu hv
  filter_upwards [fibreCentreSectionRegularTranslates W graded i u v,
    (eventually_all_finset S).mpr avoid] with a reg avoids
  filter_upwards [reg,(eventually_all_finset S).mpr avoids] with b regular vanish q
  intro cuts
  rw [localSum cuts regular q]
  apply sectionSumTop I dim T top L (fun p hp => (pr p hp).1) (localSum [] (fun _ _ => trivial))
  intro p hp out
  have dead : fibreCentreCutIdeal p.asIdeal cuts=⊤ := vanish p (mem_sdiff.mpr ⟨List.mem_toFinset.mpr hp,out⟩)
  rw [dead]; simp [coneLocalQuotientLength,Ideal.map_top,Module.length_eq_zero]

/-- Transport the local equality to any presentation of the actual plane
coordinate algebra. In particular the two variables of a pivot chart can
be used for the point lengths on both sides. -/
theorem fibreCentreSectionAssociativityMap (I : Ideal A) (T : Finset (PrimeSpectrum A)) (cuts : List A)
    (equal : ∀ q,coneLocalQuotientLength (fibreCentreCutIdeal I cuts) q=∑ p∈T,
      (coneLocalQuotientLength I p).toNat • coneLocalQuotientLength (fibreCentreCutIdeal p.asIdeal cuts) q)
    {B : Type} [CommRing B] (φ : A →+* B) (onto : Function.Surjective φ) (ker : RingHom.ker φ=fibreCentreCutIdeal ⊥ cuts)
    (q : PrimeSpectrum B) :
    coneLocalQuotientLength (I.map φ) q=∑ p∈T,(coneLocalQuotientLength I p).toNat • coneLocalQuotientLength (p.asIdeal.map φ) q := by
  have cut (J : Ideal A) : coneLocalQuotientLength (fibreCentreCutIdeal J cuts) (PrimeSpectrum.comap φ q)=coneLocalQuotientLength (J.map φ) q := by
    have cmp := fibreBoundaryQuotientLocalLength φ onto q J
    rwa [ker,←fibreCentreCutIdealSup,bot_sup_eq] at cmp
  simpa only [cut] using equal (PrimeSpectrum.comap φ q)

end
end SquareFreeQuintic
