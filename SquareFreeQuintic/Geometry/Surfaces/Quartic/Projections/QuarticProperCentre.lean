/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreIntersection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! A coordinate hyperplane of the quartic cannot contain all six of its coordinate lines. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

/-- A degree-four left image has a coordinate projection centre
which is not contained in its projective locus. -/
theorem quarticLeftProperCentre {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    ∃ (I : Fin 3 ↪ Fin 5) (w : V), w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w := by
  classical
  by_contra! contained
  let J := fibreCentreSurfaceIdeal D.a
  have hom := fibreCentreSurfaceHomogeneous D.a
  obtain ⟨v,_,on,_⟩ := quarticLeftCentreNonempty D full mixed left rows (Fin.castLEEmb (by decide))
  have atZero : (0 : V) ∈ zeroLocus ℂ J := by
    simpa only [zero_smul] using fibreCentreScaleConePoint J hom ((surfaceConePoints D.a v).mpr on) 0
  let L := ((univ : Finset (Fin 5)).erase 0).powersetCard 2
  have lines (a : L) : a.val ⊆ (univ : Finset (Fin 5)).erase 0 ∧ a.val.card = 2 :=
    mem_powersetCard.mp a.property
  choose axes hAxes using fun a : L => enumerateAxes a.val (lines a).2
  have missing (a : L) (w : V) (off : ∀ j ∉ a.val, w j = 0) : w ∈ zeroLocus ℂ J := by
    by_cases hw : w = 0
    · exact hw ▸ atZero
    let S := (univ : Finset (Fin 5)) \ a.val
    obtain ⟨I,hI⟩ := enumerateAxes S (n := 3) (by simp [S,card_sdiff_of_subset (subset_univ _),(lines a).2])
    have van (i : Fin 3) : w (I i) = 0 := off _ (mem_sdiff.mp ((hI _).mp (Set.mem_range_self i))).2
    exact (surfaceConePoints D.a w).mpr (contained I w hw van)
  let P (a : L) : PrimeSpectrum A :=
    ⟨RingHom.ker (killCompl (R := ℂ) (axes a).injective).toRingHom,RingHom.ker_isPrime _⟩
  have coord (a : L) (i : Fin 5) : (X i : A) ∈ (P a).asIdeal ↔ i ∉ a.val := by
    change killCompl (R := ℂ) (axes a).injective (X i) = 0 ↔ i ∉ a.val
    rw [←hAxes a]
    by_cases h : i ∈ Set.range (axes a)
    · obtain ⟨r,rfl⟩ := h
      simp only [killInside, X_ne_zero, Set.mem_range_self, not_true_eq_false]
    · simp only [killOutside _ _ h,h,not_false_eq_true]
  have into (a : L) : J ≤ (P a).asIdeal := by
    intro F hF
    change killCompl (R := ℂ) (axes a).injective F = 0
    apply MvPolynomial.funext
    intro t
    let z : V := Pi.single (axes a 0) (t 0) + Pi.single (axes a 1) (t 1)
    have off (i : Fin 5) (hi : i ∉ Set.range (axes a)) : z i = 0 := by
      have ne (j : Fin 2) : i ≠ axes a j := fun eq => hi ⟨j,eq.symm⟩
      simp [z,Pi.single_eq_of_ne (ne 0),Pi.single_eq_of_ne (ne 1)]
    have onz : z ∈ zeroLocus ℂ J := missing a z (fun i hi => off i (fun hr => hi ((hAxes a i).mp hr)))
    have test : z ∘ axes a = t := by
      funext j
      have ne : axes a 0 ≠ axes a 1 := (axes a).injective.ne (by decide)
      fin_cases j <;> simp [z,ne,ne.symm]
    change aeval t (killCompl (axes a).injective F) = 0
    rw [←test,axisValue _ _ off]
    exact onz F hF
  have dimLine (a : L) : affineDimension (P a).asIdeal = 2 := by
    have pol := minimalCubicCoordinateHilbert (P a).asIdeal (axes a) (fun i ho => (coord a i).mpr
      (fun hm => ho ((hAxes a i).mpr hm)))
    have bot : (P a).asIdeal.comap (rename (axes a)).toRingHom = ⊥ := by
      ext F
      change killCompl (R := ℂ) (axes a).injective (rename (axes a) F) = 0 ↔ F ∈ (⊥ : Ideal _)
      rw [killCompl_rename_app,Ideal.mem_bot]
    rw [bot] at pol
    exact (congrArg Polynomial.natDegree pol).symm.trans (bottomDim 2)
  have inj : Function.Injective P := by
    intro a b eq
    apply Subtype.ext
    ext i
    rw [←not_iff_not,←coord a,←coord b,eq]
  let M := J ⊔ Ideal.span {X (0 : Fin 5)}
  have live : (X (0 : Fin 5) : A) ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ 0),aeval_X]
    exact (D.unitCoords 0).1
  have regular : fibreCentreFilterRegular J (X (0 : Fin 5)) := by
    refine ⟨0,fun _ _ F _ h => ?_⟩
    exact ((fibreCentreSurfacePrime D.a).mem_or_mem h).resolve_right live
  have degree := (doubleOrbitLeftProjection D full mixed rows).2
  rw [left] at degree
  obtain ⟨dimJ,degJ⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 4 (by decide) degree
  obtain ⟨dimM,degM⟩ := fibreCentreFilterRegularDegree J hom _ (isHomogeneous_X ℂ 0) regular (h := 2) (by decide) dimJ
  obtain ⟨T,mem,weights,total⟩ := fibreCentreDegreeAssociativity M
    (fibreCentreLinearCutHomogeneous J hom _ (isHomogeneous_X ℂ 0)) (h := 1) dimM
  let U := L.attach.map ⟨P,inj⟩
  have cardU : U.card = 6 := by norm_num [U,L,card_powersetCard,Nat.choose]
  have sub : U ⊆ T := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    exact (mem _).mpr ⟨sup_le (into a) ((Ideal.span_singleton_le_iff_mem _).mpr
      ((coord a 0).mpr fun hm => (notMem_erase 0 _) ((lines a).1 hm))),dimLine a⟩
  let weight (p : PrimeSpectrum A) := ((coneLocalQuotientLength M p).toNat : ℚ) * affineDegree p.asIdeal
  have deg (p : PrimeSpectrum A) : 1 ≤ affineDegree p.asIdeal := one_le_affineDegree _ p.isPrime.ne_top
  have lower : (6 : ℚ) ≤ ∑ p ∈ U, weight p := by
    calc
      6 = ∑ _ ∈ U, (1 : ℚ) := by simp [cardU]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have pos : 1 ≤ (coneLocalQuotientLength M p).toNat := (weights p (sub hp)).2.2.2
        have one : (1 : ℚ) ≤ ((coneLocalQuotientLength M p).toNat : ℚ) := by exact_mod_cast pos
        simpa only [one_mul,weight] using mul_le_mul one (deg p) zero_le_one (Nat.cast_nonneg _)
  have upper : (∑ p ∈ U, weight p) ≤ affineDegree M := by
    rw [total]
    exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (deg p))
  rw [show affineDegree M = affineDegree J from degM,degJ] at upper
  norm_num at upper
  exact (by norm_num : ¬ (6 : ℚ) ≤ 4) (lower.trans upper)

end
end SquareFreeQuintic
