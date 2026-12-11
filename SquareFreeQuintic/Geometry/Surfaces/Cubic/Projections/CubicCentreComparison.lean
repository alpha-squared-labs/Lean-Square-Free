/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicQuadraticCentreLocal
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreComparison
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicQuadraticCentreLocal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! The degree budget of proper coordinate-pair sections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree Module
noncomputable section

local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

private def pointCone (w : V) : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal w,inferInstance⟩

private theorem pointConeCoordinate (w : V) (i : Fin 5) : X i ∈ (pointCone w).asIdeal ↔ w i = 0 := by
  change X i ∈ fibreCentreSurfaceIdeal w ↔ _
  rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]

private theorem coordinatePairPointCone (J : Ideal A₅)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) {i j : Fin 5} {w : V}
    (on : w ∈ zeroLocus ℂ J) (hi : w i = 0) (hj : w j = 0) :
    J ⊔ Ideal.span {X i,X j} ≤ (pointCone w).asIdeal := by
  refine sup_le ((fibreCentreConePointIdeal J hom w).mpr on) (Ideal.span_le.mpr ?_)
  rintro _ (rfl|⟨rfl⟩)
  · exact (pointConeCoordinate w i).mpr hi
  · exact (pointConeCoordinate w j).mpr hj

set_option maxHeartbeats 1400000 in
/-- A left triple of degree one on a cubic image has centre contribution two.
When its retained coordinate pairs are proper, each of their cuts bounds
the contribution at every centre point. -/
theorem cubicLeftUnitCentreComparison {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {R : BiPoly 3} (hR : sectionEquation D I R l s)
    (one : finrank (pairedField D I) K * s = 1)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1) :
    let J := fibreCentreSurfaceIdeal D.a
    ∃ (t : Fin 2 → ℂ) (U : Finset (PrimeSpectrum A₅)),
      let weight := conePairLocalEuler J (tripleFibreHyperplane I t 0) (tripleFibreHyperplane I t 1)
      (∀ p ∈ U, ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧ (∀ i, w (I i) = 0) ∧
        p.asIdeal = fibreCentreSurfaceIdeal w) ∧
      (∑ p ∈ U, weight p) = 2 ∧
      ∀ p ∈ U, ∀ k : Fin 3, weight p ≤
        conePairLocalEuler J (X (I (k.succAbove 0))) (X (I (k.succAbove 1))) p := by
  classical
  intro J
  have hom := fibreCentreSurfaceHomogeneous D.a
  have small : finrank (pairedField D I) K * s ≤ 2 := by omega
  have degree := (cubicLeftProjectionImage D full mixed three I hR small).2
  obtain ⟨dimJ,degJ⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 3 (by decide) degree
  obtain ⟨w,nw,zeros,off⟩ := cubicLeftCentreProper D full degree I
  have miss : ∃ v : V, v ≠ 0 ∧ (∀ i, v (I i) = 0) ∧ v ∉ zeroLocus ℂ J :=
    ⟨w,nw,zeros,fun h => off ((surfaceConePoints D.a w).mp h)⟩
  obtain ⟨T,points,cover⟩ := coordinateCentrePointCones J hom I miss
  have gen := (cubicSpanTripleField D full I hR one).1
  have live := (D.unitCoords (I 0)).1
  obtain ⟨F,nF,fibre⟩ := birationalTripleOutsideFibre D.a I live (leftTripleRatioIndependent D full I) gen
  have special (z : V) (hz : z ∈ T) (k : Fin 3) :
      (pointCone z).asIdeal ∈
        (J ⊔ Ideal.span {X (I (k.succAbove 0)),X (I (k.succAbove 1))}).minimalPrimes := by
    obtain ⟨nz,axes,on⟩ := points z hz
    have incl := coordinatePairPointCone J hom on (axes (k.succAbove 0)) (axes (k.succAbove 1))
    have dimZ := (fibreCentrePointConeDegree z nz).1
    have lower := fibreCentreQuotientDimension incl
    change affineDimension (fibreCentreSurfaceIdeal z) ≤ _ at lower
    rw [dimZ] at lower
    have apart : I (k.succAbove 0) ≠ I (k.succAbove 1) :=
      I.injective.ne (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1))
    have upper := proper _ _ apart
    exact topMinimal (h := 0) (le_antisymm upper lower) incl dimZ
  have general (t : Fin 2 → ℂ) (ht : aeval t F ≠ 0) (z : V) (hz : z ∈ T) :
      (pointCone z).asIdeal ∈ (tripleFibreSection J I t).minimalPrimes := by
    obtain ⟨a,chart⟩ := fibre t ht
    obtain ⟨dim,_,_⟩ := tripleFibreSectionPointCones J hom I t a chart miss
    obtain ⟨nz,axes,on⟩ := points z hz
    have hn := fibreCentreLinearCutHomogeneous _
      (fibreCentreLinearCutHomogeneous J hom _ (tripleFibreHyperplaneHomogeneous I t 0))
      _ (tripleFibreHyperplaneHomogeneous I t 1)
    have atCut := (tripleFibreSection_atInfinity J I t z (axes 0)).mpr ⟨on,axes⟩
    exact topMinimal dim ((fibreCentreConePointIdeal _ hn z).mpr atCut) (fibreCentrePointConeDegree z nz).1
  obtain ⟨t,ht,cmp⟩ := tripleFibreSpecialization J hom I T F nF
    (fun z hz => ⟨(points z hz).1,(points z hz).2.2,(points z hz).2.1⟩) special general
  obtain ⟨a,chart⟩ := fibre t ht
  have reg : J.colon {tripleFibreHyperplane I t 0} = J := le_antisymm
    (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem (Submodule.mem_colon_singleton.mp h)
      |>.resolve_right (tripleFibreHyperplane_notMem D full I t 0)) Ideal.le_colon
  have pivot : X (I 0) ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X]
    exact live
  obtain ⟨_,U,_,atCentre,_,total⟩ := tripleFibreCentreDegree J hom dimJ I t a pivot reg chart miss
  rw [degJ] at total
  norm_num at total
  refine ⟨t,U,atCentre,by exact_mod_cast total,fun p hp k => ?_⟩
  obtain ⟨v,nv,on,axes,eq⟩ := atCentre p hp
  obtain ⟨z,hz,c,scale⟩ := cover v on axes nv
  have nc : c ≠ 0 := fun h => nv (by simpa only [h,zero_smul] using scale)
  have same : p = pointCone z := PrimeSpectrum.ext
    (eq.trans ((congrArg fibreCentreSurfaceIdeal scale).trans (fibreCentrePointConeScale z nc)))
  rw [same]
  exact cmp z hz k

private theorem nonvertexCentreZeros (J : Ideal A₅)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (noVertex : ∀ p : Fin 5, Pi.single p (1 : ℂ) ∉ zeroLocus ℂ J)
    (I : Fin 3 ↪ Fin 5) {w : V} (nw : w ≠ 0) (on : w ∈ zeroLocus ℂ J)
    (zeros : ∀ t, w (I t) = 0) {i : Fin 5} (outside : ∀ t, I t ≠ i) : w i ≠ 0 := by
  classical
  intro wi
  obtain ⟨p,wp⟩ : ∃ p, w p ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  let Z : Finset (Fin 5) := insert i (univ.map I)
  have iz : i ∉ univ.map I := by
    simpa only [mem_map,mem_univ,true_and,not_exists] using outside
  have zero (j : Fin 5) (hj : j ∈ Z) : w j = 0 := by
    rcases mem_insert.mp hj with rfl|h
    · exact wi
    · obtain ⟨t,_,rfl⟩ := mem_map.mp h
      exact zeros t
  have pz : p ∉ Z := fun hp => wp (zero p hp)
  have all : insert p Z = univ := by
    apply Finset.eq_univ_of_card
    rw [card_insert_of_notMem pz,show Z = _ from rfl,card_insert_of_notMem iz,card_map,card_univ]
    decide
  have norm : (w p)⁻¹ • w = Pi.single p (1 : ℂ) := by
    funext j
    by_cases jp : j = p
    · simp [jp,Pi.smul_apply,smul_eq_mul,wp]
    · have jz : j ∈ Z := (mem_insert.mp (all ▸ mem_univ j)).resolve_left jp
      simp [Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne jp,zero j jz]
  exact noVertex p (norm ▸ fibreCentreScaleConePoint J hom on (w p)⁻¹)

set_option maxHeartbeats 1600000 in
/-- A proper coordinate-pair cut spends at least one degree at each of
the two other triple centres through that pair. The points of the given
centre therefore contribute at most one in total. -/
theorem cubicLeftCentreCoordinatePairBudget {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) (k : Fin 3) (U : Finset (PrimeSpectrum A₅))
    (support : ∀ p ∈ U, ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ (fibreCentreSurfaceIdeal D.a) ∧
      (∀ j, w (I j) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w) :
    (∑ p ∈ U, conePairLocalEuler (fibreCentreSurfaceIdeal D.a) (X (I (k.succAbove 0)))
      (X (I (k.succAbove 1))) p) ≤ 1 := by
  classical
  let J := fibreCentreSurfaceIdeal D.a
  have hom := fibreCentreSurfaceHomogeneous D.a
  obtain ⟨B,_,_,Q,hQ,qB⟩ := two
  have noVertex (p : Fin 5) : Pi.single p (1 : ℂ) ∉ zeroLocus ℂ J := fun on =>
    cubicLeftQuadraticNoVertex D full mixed three B hQ qB p ((surfaceConePoints D.a _).mp on)
  have degree := (cubicLeftProjectionImage D full mixed three B hQ qB.le).2
  obtain ⟨dimJ,degJ⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 3 (by decide) degree
  let i := I (k.succAbove 0)
  let j := I (k.succAbove 1)
  have ij : i ≠ j := I.injective.ne (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨u,v,uv,outU,outV⟩ := centreOmittedPair I
  have other (a : Fin 5) (outside : ∀ h, I h ≠ a) :
      ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧ w i = 0 ∧ w j = 0 ∧ w a = 0 ∧
        ∀ b, b ∉ ({i,j,a} : Finset (Fin 5)) → w b ≠ 0 := by
    have ia : i ≠ a := outside (k.succAbove 0)
    have ja : j ≠ a := outside (k.succAbove 1)
    obtain ⟨L,range⟩ := enumerateAxes ({i,j,a} : Finset (Fin 5)) (n := 3) (by simp [ij,ia,ja])
    obtain ⟨_,_,P,cut,q⟩ := rows L
    obtain ⟨T,⟨w,hw⟩,centres,_⟩ := cubicLeftCentreFinite D full mixed three L cut q
    obtain ⟨nw,on,axes⟩ := centres w hw
    have onJ := (surfaceConePoints D.a w).mpr on
    have van (b : Fin 5) (hb : b ∈ ({i,j,a} : Finset (Fin 5))) : w b = 0 := by
      obtain ⟨r,rfl⟩ := (range b).mpr hb
      exact axes r
    refine ⟨w,nw,onJ,van i (by simp),van j (by simp),van a (by simp),fun b hb => ?_⟩
    exact nonvertexCentreZeros J hom noVertex L nw onJ axes
      (fun r eq => hb ((range b).mp ⟨r,eq⟩))
  obtain ⟨a,na,onA,ai,aj,au,liveA⟩ := other u outU
  obtain ⟨b,nb,onB,bi,bj,bv,_⟩ := other v outV
  let N := J ⊔ Ideal.span {X i,X j}
  have subA : N ≤ (pointCone a).asIdeal := coordinatePairPointCone J hom onA ai aj
  have subB : N ≤ (pointCone b).asIdeal := coordinatePairPointCone J hom onB bi bj
  have dimA := (fibreCentrePointConeDegree a na).1
  have dimB := (fibreCentrePointConeDegree b nb).1
  have dimN : affineDimension N = 1 := le_antisymm (proper i j ij) (dimA ▸ fibreCentreQuotientDimension subA)
  have ab : pointCone a ≠ pointCone b := by
    intro same
    have va : v ∉ ({i,j,u} : Finset (Fin 5)) := by
      simp [show v ≠ i from (outV (k.succAbove 0)).symm,
        show v ≠ j from (outV (k.succAbove 1)).symm,uv.symm]
    apply liveA v va
    apply (pointConeCoordinate a v).mp
    rw [same]
    exact (pointConeCoordinate b v).mpr bv
  have outside (w : V) (c : Fin 5) (out : ∀ h, I h ≠ c) (wc : w c = 0) : pointCone w ∉ U := by
    intro hw
    obtain ⟨z,nz,on,axes,eq⟩ := support _ hw
    have zc : z c = 0 := by
      apply (pointConeCoordinate z c).mp
      change X c ∈ fibreCentreSurfaceIdeal z
      rw [←eq]
      exact (pointConeCoordinate w c).mpr wc
    exact nonvertexCentreZeros J hom noVertex I nz on axes out zc
  have outA := outside a u outU au
  have outB := outside b v outV bv
  have live : X i ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  have reg : J.colon {X i} = J := le_antisymm
    (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem (Submodule.mem_colon_singleton.mp h)
      |>.resolve_right live) Ideal.le_colon
  obtain ⟨S,top,_,budget⟩ := fibreCentrePairDegree J hom (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j) reg dimJ
    (by simpa only [N,Ideal.span_insert,sup_assoc] using dimN)
  have member (p : PrimeSpectrum A₅) : p ∈ S ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1 := by
    simpa only [N,Ideal.span_insert,sup_assoc] using top p
  let W (p : PrimeSpectrum A₅) := (conePairLocalEuler J (X i) (X j) p : ℚ) * affineDegree p.asIdeal
  have nonneg (p : PrimeSpectrum A₅) (hp : p ∈ S) : 0 ≤ W p := by
    obtain ⟨incl,dp⟩ := (member p).mp hp
    have e := conePairLocalEulerNonneg J (X i) (X j) p (topMinimal dimN incl dp)
    exact mul_nonneg (by exact_mod_cast e) ((zero_le_one : (0 : ℚ) ≤ 1).trans
      (one_le_affineDegree p.asIdeal p.isPrime.ne_top))
  have pointWeight (w : V) (nw : w ≠ 0) (on : w ∈ zeroLocus ℂ J) (incl : N ≤ (pointCone w).asIdeal) :
      1 ≤ W (pointCone w) := by
    have ⟨dim,deg⟩ := fibreCentrePointConeDegree w nw
    have e := pointCutEulerPositive J hom dimJ (X i) (X j) (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j)
      live w nw on (topMinimal dimN incl dim)
    change 1 ≤ (conePairLocalEuler J (X i) (X j) _ : ℚ) * affineDegree (fibreCentreSurfaceIdeal w)
    rw [deg,mul_one]
    exact_mod_cast e
  have atU (p : PrimeSpectrum A₅) (hp : p ∈ U) : p ∈ S ∧
      W p = (conePairLocalEuler J (X i) (X j) p : ℚ) := by
    obtain ⟨w,nw,on,axes,eq⟩ := support p hp
    have same : p = pointCone w := PrimeSpectrum.ext eq
    obtain ⟨dw,degw⟩ := fibreCentrePointConeDegree w nw
    have below := coordinatePairPointCone J hom on (axes (k.succAbove 0)) (axes (k.succAbove 1))
    refine ⟨(member p).mpr (same.symm ▸ ⟨below,dw⟩),?_⟩
    have degp : affineDegree p.asIdeal = 1 := eq ▸ degw
    dsimp only [W]
    rw [degp,mul_one]
  have sub : insert (pointCone a) (insert (pointCone b) U) ⊆ S := by
    exact insert_subset_iff.mpr ⟨(member _).mpr ⟨subA,dimA⟩,insert_subset_iff.mpr
      ⟨(member _).mpr ⟨subB,dimB⟩,fun p hp => (atU p hp).1⟩⟩
  have order := sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nonneg p hp)
  rw [sum_insert (by simp [ab,outA]),sum_insert outB,←budget,degJ] at order
  norm_num at order
  have bound : (∑ p ∈ U, W p) ≤ 1 := by
    linarith only [order,pointWeight a na onA subA,pointWeight b nb onB subB]
  rw [sum_congr rfl (fun p hp => (atU p hp).2)] at bound
  exact_mod_cast bound

/-- For proper coordinate pairs, the degrees of the ten actual triples
cannot mix one and two when each has degree at most two. -/
theorem cubicLeftAllQuadraticOfProperPairs {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {R : BiPoly 3} (hR : sectionEquation D I R l s)
    (small : finrank (pairedField D I) K * s ≤ 2) : finrank (pairedField D I) K * s = 2 := by
  obtain ⟨finite,_⟩ := surfaceLeftTripleFinite D full I
  have positive : 0 < finrank (pairedField D I) K * s := by
    rw [←pairedLeftProjectionRank D full I hR]
    exact Module.finrank_pos
  by_contra different
  have one : finrank (pairedField D I) K * s = 1 := by omega
  obtain ⟨t,U,support,total,cmp⟩ := cubicLeftUnitCentreComparison D full mixed three I hR one proper
  have order := sum_le_sum (fun p hp => cmp p hp 0)
  have budget := cubicLeftCentreCoordinatePairBudget D full mixed three rows two proper I 0 U support
  rw [total] at order
  omega

/-- At a triple centre in the proper-pair case, each retained pair has
local Euler intersection number one. -/
theorem cubicLeftCentreCoordinatePairEuler {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s ≤ 2)
    (two : ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (R : BiPoly 3),
      sectionEquation D I R l s ∧ finrank (pairedField D I) K * s = 2)
    (proper : ∀ i j : Fin 5, i ≠ j →
      affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ 1)
    (I : Fin 3 ↪ Fin 5) (w : V) (nw : w ≠ 0) (on : w ∈ zeroLocus ℂ (fibreCentreSurfaceIdeal D.a))
    (axes : ∀ a, w (I a) = 0) (k : Fin 3) :
    let J := fibreCentreSurfaceIdeal D.a
    let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal w,inferInstance⟩
    let i := I (k.succAbove 0)
    let j := I (k.succAbove 1)
    P.asIdeal ∈ (J ⊔ Ideal.span {X i,X j}).minimalPrimes ∧ conePairLocalEuler J (X i) (X j) P = 1 := by
  classical
  intro J P i j
  have support (p : PrimeSpectrum A₅) (hp : p ∈ ({P} : Finset _)) :
      ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧ (∀ a, w (I a) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w := by
    rw [mem_singleton] at hp
    exact ⟨w,nw,on,axes,congrArg PrimeSpectrum.asIdeal hp⟩
  have bound := cubicLeftCentreCoordinatePairBudget D full mixed three rows two proper I k {P} support
  rw [sum_singleton] at bound
  have hom := fibreCentreSurfaceHomogeneous D.a
  have incl := coordinatePairPointCone J hom on (axes (k.succAbove 0)) (axes (k.succAbove 1))
  have dimP := (fibreCentrePointConeDegree w nw).1
  have ij : i ≠ j := I.injective.ne (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have dim : affineDimension (J ⊔ Ideal.span {X i,X j}) = 1 :=
    le_antisymm (proper i j ij) (dimP ▸ fibreCentreQuotientDimension incl)
  have minimal := topMinimal dim incl dimP
  obtain ⟨B,_,_,Q,hQ,qB⟩ := two
  have deg := (cubicLeftProjectionImage D full mixed three B hQ qB.le).2
  have dimJ := (fibreCentreProjectedConeDegree D.a D.normalized.1 3 (by decide) deg).1
  have live : X i ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  have pos := pointCutEulerPositive J hom dimJ (X i) (X j) (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j)
    live w nw on minimal
  exact ⟨minimal,le_antisymm bound pos⟩

end
end SquareFreeQuintic
