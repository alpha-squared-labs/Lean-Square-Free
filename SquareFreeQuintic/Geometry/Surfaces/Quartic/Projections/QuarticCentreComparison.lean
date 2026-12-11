/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCoordinatePairDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentrePairPencil
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! Pointwise comparison of the actual centre contributions with the three coordinate-pair cuts. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

/-- When all centre lines of the quartic double orbit are proper,
the local contribution three on each centre can be charged pointwise
to each of the three coordinate-pair cuts containing that centre. -/
theorem quarticLeftCentreComparison {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (miss : ∀ I : Fin 3 ↪ Fin 5, ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w)
    (I : Fin 3 ↪ Fin 5) :
    let J := fibreCentreSurfaceIdeal D.a
    ∃ (s : Fin 2 → ℂ) (U : Finset (PrimeSpectrum A)),
      let weight := conePairLocalEuler J (tripleFibreHyperplane I s 0) (tripleFibreHyperplane I s 1)
      (∀ p ∈ U, ∃ w : V, w ≠ 0 ∧ fibreCentreOnProjectedSurface D.a w ∧
        (∀ i, w (I i) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w) ∧
      (∑ p ∈ U, weight p) = 3 ∧
      ∀ p ∈ U, ∀ k : Fin 3, weight p ≤
        conePairLocalEuler J (X (I (k.succAbove 0))) (X (I (k.succAbove 1))) p := by
  classical
  intro J
  have hom := fibreCentreSurfaceHomogeneous D.a
  obtain ⟨w,wn,zero,off⟩ := miss I
  have missing : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J :=
    ⟨w,wn,zero,fun h => off ((surfaceConePoints D.a w).mp h)⟩
  obtain ⟨T,pts,cover⟩ := coordinateCentrePointCones J hom I missing
  let P (z : V) : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal z,inferInstance⟩
  let g (s : Fin 2 → ℂ) := tripleFibreHyperplane I s 0
  let f (s : Fin 2 → ℂ) := tripleFibreHyperplane I s 1
  let N := tripleFibreSection J I
  have properPair (k : Fin 3) :
      affineDimension (J ⊔ Ideal.span {X (I (k.succAbove 0)),X (I (k.succAbove 1))}) = 1 := by
    have diff : I (k.succAbove 0) ≠ I (k.succAbove 1) :=
      I.injective.ne (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1))
    exact (quarticLeftCoordinatePairDegree D full mixed left right rows miss _ _ diff).1
  have special (z : V) (hz : z ∈ T) (k : Fin 3) :
      (P z).asIdeal ∈ (J ⊔ Ideal.span {X (I (k.succAbove 0)),X (I (k.succAbove 1))}).minimalPrimes := by
    obtain ⟨nz,axes,on⟩ := pts z hz
    have mem (i : Fin 3) : X (I i) ∈ (P z).asIdeal := by
      change X (I i) ∈ fibreCentreSurfaceIdeal z
      rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X]
      exact axes i
    have incl : J ⊔ Ideal.span {X (I (k.succAbove 0)),X (I (k.succAbove 1))} ≤ (P z).asIdeal := by
      refine sup_le ((fibreCentreConePointIdeal J hom z).mpr on) (Ideal.span_le.mpr ?_)
      rintro _ (rfl|rfl) <;> exact mem _
    exact topMinimal (properPair k) incl (fibreCentrePointConeDegree z nz).1
  obtain ⟨d,nd,_,cut⟩ := quarticLeftCentreDegree D full mixed left rows I (miss I)
  have hn (s : Fin 2 → ℂ) : ∀ F ∈ N s, ∀ n, homogeneousComponent n F ∈ N s :=
    fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous J hom _ (tripleFibreHyperplaneHomogeneous I s 0))
      _ (tripleFibreHyperplaneHomogeneous I s 1)
  have general (s : Fin 2 → ℂ) (hs : aeval s d ≠ 0) (z : V) (hz : z ∈ T) :
      (P z).asIdeal ∈ (N s).minimalPrimes := by
    obtain ⟨a,chart,_⟩ := cut s hs
    obtain ⟨dim,_,_⟩ := tripleFibreSectionPointCones J hom I s a chart missing
    obtain ⟨nz,axes,on⟩ := pts z hz
    have point := (tripleFibreSection_atInfinity J I s z (axes 0)).mpr ⟨on,axes⟩
    have incl : N s ≤ (P z).asIdeal := (fibreCentreConePointIdeal (N s) (hn s) z).mpr point
    exact topMinimal dim incl (fibreCentrePointConeDegree z nz).1
  obtain ⟨s,hs,cmp⟩ := tripleFibreSpecialization J hom I T d nd
    (fun z hz => ⟨(pts z hz).1,(pts z hz).2.2,(pts z hz).2.1⟩) special general
  obtain ⟨_,_,_,U,_,atCentre,_,total⟩ := cut s hs
  refine ⟨s,U,atCentre,total,fun p hp k => ?_⟩
  obtain ⟨v,nv,on,zeros,eq⟩ := atCentre p hp
  obtain ⟨z,hz,t,scale⟩ := cover v ((surfaceConePoints D.a v).mpr on) zeros nv
  have nt : t ≠ 0 := fun h => nv (by simpa only [h,zero_smul] using scale)
  have same : p = P z := PrimeSpectrum.ext (eq.trans ((congrArg fibreCentreSurfaceIdeal scale).trans (fibreCentrePointConeScale z nt)))
  rw [same]
  exact cmp z hz k

end
end SquareFreeQuintic
