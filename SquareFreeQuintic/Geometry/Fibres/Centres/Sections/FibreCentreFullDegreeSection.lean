/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreZeroConeCut
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreZeroConeCut
import Mathlib.Tactic

/-! Common full-degree sections with all their scheme length on one affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin (r+1)) ℂ
local notation "B" => MvPolynomial (Fin r) ℂ

/-- Projective and affine conclusions for one plane section, in the original coordinates. -/
def fibreCentreSectionHasDegree (I : Ideal A) (i : Fin (r+1)) (x y : A) (e : ℕ) : Prop :=
  let S := fibreCentreCutIdeal I [x,y]
  let J := S.map (TauCeti.dehomogenize (R := ℂ) i).toRingHom
  affineDimension S=1 ∧ affineDegree S=(e:ℚ) ∧
    (∀ z∈zeroLocus ℂ S,z i=0 → z=0) ∧ Module.Finite ℂ (B ⧸ J) ∧ Module.finrank ℂ (B ⧸ J)=e

/-- Filter-regularity on both the cone and its divisor at infinity suffices
for its whole Hilbert degree to appear as finite affine length. -/
theorem fibreCentreFullDegreeSection (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (dim : affineDimension I=3) (e : ℕ) (deg : affineDegree I=(e:ℚ))
    (i : Fin (r+1)) (live : ∀ p : PrimeSpectrum A,I≤p.asIdeal → affineDimension p.asIdeal=3 → X i∉p.asIdeal)
    (x y : A) (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (reg : fibreCentreFilterRegular I x ∧ fibreCentreFilterRegular (I⊔Ideal.span {x}) y)
    (inf : let H := I⊔Ideal.span {X i}; fibreCentreFilterRegular H x ∧ fibreCentreFilterRegular (H⊔Ideal.span {x}) y) :
    fibreCentreSectionHasDegree I i x y e := by
  let S := fibreCentreCutIdeal I [x,y]
  obtain ⟨d1,g1⟩ := fibreCentreFilterRegularDegree I hom x hx reg.1 (h := 2) (by decide) dim
  obtain ⟨d2,g2⟩ := fibreCentreFilterRegularDegree _ (fibreCentreLinearCutHomogeneous I hom x hx) y hy reg.2 (h := 1) (by decide) d1
  have gS : affineDegree S=(e:ℚ) := g2.trans (g1.trans deg)
  obtain ⟨n,_,powers⟩ := fibreCentreLowerConeCut _ (fibreCentreLinearCutHomogeneous I hom (X i) (isHomogeneous_X ..))
    (fibreCentreInfinityDimension I hom dim i live) x y hx hy inf.1 inf.2
  have away : ∀ z∈zeroLocus ℂ S,z i=0 → z=0 := by
    intro z hz zi
    have inc : S⊔Ideal.span {X i}≤RingHom.ker (aeval z).toRingHom :=
      sup_le (fun f hf => hz f hf) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by change aeval z (X i)=0; simpa only [aeval_X] using zi)))
    funext j
    have mem := powers j
    rw [fibreCentreCutIdealSup] at mem
    have vanish : (aeval z) (X j^n)=0 := inc mem
    rw [map_pow,aeval_X] at vanish
    exact eq_zero_of_pow_eq_zero vanish
  exact ⟨d2,gS,away,fibreCentreSectionDegree S (doubleHom I hom x y hx hy) i away d2 e gS⟩

end
end SquareFreeQuintic
