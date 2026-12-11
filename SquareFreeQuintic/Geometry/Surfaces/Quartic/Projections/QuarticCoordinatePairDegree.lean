/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreIntersection
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSamuel
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! The degree budget for a coordinate-pair cut in the quartic double orbit. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

theorem conePairLocalEulerNonneg {R : Type} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (g f : R) (p : PrimeSpectrum R)
    (minp : p.asIdeal ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes) :
    0 ≤ conePairLocalEuler J g f p := by
  obtain ⟨_,lim⟩ := conePairLocalSamuel J g f p minp
  have h := ge_of_tendsto' lim (fun _ => by positivity)
  exact_mod_cast (show 0 ≤ (conePairLocalEuler J g f p : ℝ) by linarith)

private theorem coordinatePairInTriple {i j k : Fin 5} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ∃ I : Fin 3 ↪ Fin 5, i ∈ Set.range I ∧ j ∈ Set.range I ∧
      ∀ h, I h = i ∨ I h = j ∨ I h = k := by
  classical
  obtain ⟨I,range⟩ := enumerateAxes ({i,j,k} : Finset (Fin 5)) (n := 3)
    (by simp [ij,ki.symm,kj.symm])
  exact ⟨I,(range i).mpr (by simp),(range j).mpr (by simp),fun h => by
    simpa only [mem_insert,mem_singleton] using (range (I h)).mp (Set.mem_range_self h)⟩

/-- With no coordinate centre line contained in the original quartic,
each coordinate-pair cut is proper. Its local Euler numbers are
nonnegative and sum to four over the actual point cones. -/
theorem quarticLeftCoordinatePairDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (miss : ∀ I : Fin 3 ↪ Fin 5, ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w)
    (i j : Fin 5) (ne : i ≠ j) :
    let J := fibreCentreSurfaceIdeal D.a
    let N := J ⊔ Ideal.span {X i,X j}
    affineDimension N = 1 ∧ ∃ U : Finset (PrimeSpectrum A),
      (∀ p, p ∈ U ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1) ∧
      (∀ p ∈ U, 0 ≤ conePairLocalEuler J (X i) (X j) p) ∧
      ∑ p ∈ U, conePairLocalEuler J (X i) (X j) p = 4 := by
  classical
  intro J N
  have hom := fibreCentreSurfaceHomogeneous D.a
  have miss' (I : Fin 3 ↪ Fin 5) : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J := by
    obtain ⟨w,nw,zero,off⟩ := miss I
    exact ⟨w,nw,zero,fun h => off ((surfaceConePoints D.a w).mp h)⟩
  choose S points cover using fun I => coordinateCentrePointCones J hom I (miss' I)
  let T := (univ.biUnion S).filter (fun z => z i = 0 ∧ z j = 0)
  have cutEq : N = (J ⊔ Ideal.span {X i}) ⊔ Ideal.span {X j} := by
    simp only [N,Ideal.span_insert,sup_assoc]
  have hn : ∀ F ∈ N, ∀ n, homogeneousComponent n F ∈ N := by
    rw [cutEq]
    exact fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous J hom _ (isHomogeneous_X ℂ i))
      _ (isHomogeneous_X ℂ j)
  have atCut (w : V) : w ∈ zeroLocus ℂ N ↔ w ∈ zeroLocus ℂ J ∧ w i = 0 ∧ w j = 0 := by
    change N ≤ RingHom.ker (aeval (R := ℂ) w).toRingHom ↔ _
    rw [cutEq,sup_le_iff,sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    simp only [RingHom.mem_ker,and_assoc]
    change (w ∈ zeroLocus ℂ J ∧ aeval (R := ℂ) w (X i) = 0 ∧ aeval (R := ℂ) w (X j) = 0) ↔ _
    rw [aeval_X,aeval_X]
  have inside (w : V) (hw : w ∈ T) : w ≠ 0 ∧ w ∈ zeroLocus ℂ N := by
    obtain ⟨mem,zi,zj⟩ := mem_filter.mp hw
    obtain ⟨I,_,hm⟩ := mem_biUnion.mp mem
    obtain ⟨nz,_,on⟩ := points I w hm
    exact ⟨nz,(atCut w).mpr ⟨on,zi,zj⟩⟩
  have coverNonzero (w : V) (hw : w ∈ zeroLocus ℂ N) (nw : w ≠ 0) :
      ∃ z ∈ T, ∃ c : ℂ, w = c • z := by
    obtain ⟨on,wi,wj⟩ := (atCut w).mp hw
    obtain ⟨k,ki,kj,wk⟩ := quarticLeftPairZeros D full mixed right rows w
      ((surfaceConePoints D.a w).mp on) ne wi wj
    obtain ⟨I,⟨u,iu⟩,⟨v,jv⟩,used⟩ := coordinatePairInTriple ne ki kj
    have zero (a : Fin 3) : w (I a) = 0 := (used a).elim (fun h => h.symm ▸ wi)
      (fun h => h.elim (fun hj => hj.symm ▸ wj) (fun hk => hk.symm ▸ wk))
    obtain ⟨z,hz,t,eq⟩ := cover I w on zero nw
    have axes := (points I z hz).2.1
    exact ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨I,mem_univ _,hz⟩,iu ▸ axes u,jv ▸ axes v⟩,t,eq⟩
  have nonempty : T.Nonempty := by
    obtain ⟨k,_,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card from by simp [ne])
    have off : k ≠ i ∧ k ≠ j := by simpa only [mem_insert,mem_singleton,not_or] using out
    obtain ⟨I,⟨u,iu⟩,⟨v,jv⟩,_⟩ := coordinatePairInTriple ne off.1 off.2
    obtain ⟨w,nw,on,zero⟩ := quarticLeftCentreNonempty D full mixed left rows I
    obtain ⟨z,hz,_,_⟩ := coverNonzero w ((atCut w).mpr ⟨(surfaceConePoints D.a w).mpr on,iu ▸ zero u,jv ▸ zero v⟩) nw
    exact ⟨z,hz⟩
  have covers (w : V) (hw : w ∈ zeroLocus ℂ N) : ∃ z ∈ T, ∃ c : ℂ, w = c • z := by
    by_cases nw : w = 0
    · obtain ⟨z,hz⟩ := nonempty
      exact ⟨z,hz,0,by simp [nw]⟩
    · exact coverNonzero w hw nw
  obtain ⟨dimN,on⟩ := fibreCentreSectionPointCones N hn T nonempty inside covers
  have degree := (doubleOrbitLeftProjection D full mixed rows).2
  rw [left] at degree
  obtain ⟨dimJ,degJ⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 4 (by decide) degree
  have live : X i ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  have regular : J.colon {X i} = J :=
    le_antisymm (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem (Submodule.mem_colon_singleton.mp h)
      |>.resolve_right live) Ideal.le_colon
  obtain ⟨U,top,_,sum⟩ := fibreCentrePairDegree J hom (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j) regular dimJ
    (cutEq ▸ dimN)
  have member (p : PrimeSpectrum A) : p ∈ U ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1 := by rw [cutEq]; exact top p
  have rayDegree (p : PrimeSpectrum A) (hp : p ∈ U) : affineDegree p.asIdeal = 1 := by
    obtain ⟨w,hw,eq⟩ := (on p).mp ((member p).mp hp)
    rw [eq]
    exact (fibreCentrePointConeDegree w (inside w hw).1).2
  refine ⟨dimN,U,member,?_,?_⟩
  · intro p hp
    obtain ⟨incl,dp⟩ := (member p).mp hp
    exact conePairLocalEulerNonneg J _ _ p (topMinimal dimN incl dp)
  · have sums : (∑ p ∈ U, (conePairLocalEuler J (X i) (X j) p : ℚ) * affineDegree p.asIdeal) =
        ∑ p ∈ U, (conePairLocalEuler J (X i) (X j) p : ℚ) := by
      apply sum_congr rfl
      intro p hp
      rw [rayDegree p hp,mul_one]
    rw [sums,degJ] at sum
    exact_mod_cast sum.symm

end
end SquareFreeQuintic
