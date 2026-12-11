/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreVertexTransport
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticCoordinateVertices
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticProperCentre
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import Mathlib.Tactic

/-! Regularity at the five actual left vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree Fin.NatCast
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

theorem quarticLeftVertexOn {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (j : Fin 5) :
    j.insertNth (α := fun _ => ℂ) 1 (0 : Fin 4 → ℂ) ∈ zeroLocus ℂ (fibreCentreSurfaceIdeal D.a) := by
  rw [fibreCentreVertexNormalization]
  exact (surfaceConePoints D.a _).mpr (quarticLeftCoordinateVertices D full mixed left right rows j)

theorem quarticLeftVertexChartContains {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (j : Fin 5) :
    (fibreCentreSurfaceIdeal D.a).map (TauCeti.dehomogenize (R := ℂ) j).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) (0 : Fin 4 → ℂ)).toRingHom :=
  fibreCentreClosedChartIdealInPoint _ j 0 (quarticLeftVertexOn D full mixed left right rows j)

private theorem quarticVertexRegularExists {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    let J := fibreCentreSurfaceIdeal D.a
    let on := quarticLeftVertexChartContains D full mixed left right rows
    let point (j : Fin 5) := fibreCentreClosedChartPoint (J.map (TauCeti.dehomogenize (R := ℂ) j).toRingHom) 0
      (on j)
    ∃ j : Fin 5, let R := Localization.AtPrime (point j).asIdeal
      IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R := by
  classical
  intro J on point
  obtain ⟨I,w,nw,wzero,off⟩ := quarticLeftProperCentre D full mixed left rows
  have missing : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J :=
    ⟨w,nw,wzero,fun h => off ((surfaceConePoints D.a w).mp h)⟩
  obtain ⟨d,_,⟨s,hs⟩,sectionData⟩ := quarticLeftCentreDegree D full mixed left rows I ⟨w,nw,wzero,off⟩
  obtain ⟨z,hz,_,T,top,_,_,total⟩ := sectionData s hs
  let N := tripleFibreSection J I s
  let g := tripleFibreHyperplane I s 0
  let f := tripleFibreHyperplane I s 1
  let weight := conePairLocalEuler J g f
  let v (j : Fin 5) : V := j.insertNth (α := fun _ => ℂ) 1 0
  let P (j : Fin 5) : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal (v j),inferInstance⟩
  let U := (univ : Finset (Fin 5)) \ univ.map I
  have cardU : U.card = 2 := by simp [U,card_sdiff_of_subset (subset_univ _)]
  have two : 1 < U.card := by rw [cardU]; decide
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp two
  have zero (a : Fin 5) (ha : a ∈ U) (i : Fin 3) : v a (I i) = 0 := by
    rw [show v a = _ from fibreCentreVertexNormalization a]
    exact Pi.single_eq_of_ne (fun eq => (mem_sdiff.mp ha).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)) _
  have hom := fibreCentreSurfaceHomogeneous D.a
  have hg := tripleFibreHyperplaneHomogeneous I s 0
  have hf := tripleFibreHyperplaneHomogeneous I s 1
  have homN := fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous J hom g hg) f hf
  have dimN : affineDimension N = 1 := (tripleFibreSectionPointCones J hom I s z hz missing).1
  have eqN : N = J ⊔ Ideal.span {g,f} := by
    simp only [N,tripleFibreSection,Ideal.span_insert,sup_assoc,g,f]
  have minOfMem (p : PrimeSpectrum A) (hp : p ∈ T) : p.asIdeal ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes := by
    obtain ⟨below,dimP,_⟩ := (top p).mp hp
    rw [←eqN]
    exact topMinimal dimN below dimP
  have inT (a : Fin 5) (ha : a ∈ U) : P a ∈ T := by
    have lies := quarticLeftVertexOn D full mixed left right rows a
    have point := (tripleFibreSection_atInfinity J I s (v a) (zero a ha 0)).mpr ⟨lies,zero a ha⟩
    have va : v a a = 1 := Fin.insertNth_apply_same ..
    refine (top _).mpr ⟨(fibreCentreConePointIdeal N homN (v a)).mpr point,
      (fibreCentrePointConeDegree (v a) (fun e => one_ne_zero (va.symm.trans (congrFun e a)))).1,?_⟩
    change X (I 0) ∈ fibreCentreSurfaceIdeal (v a)
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X]
    exact zero a ha 0
  have ne : P j ≠ P k := by
    intro h
    have mem : X j ∈ (P k).asIdeal := by
      change X j ∈ fibreCentreSurfaceIdeal (v k)
      rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X,
        show v k = _ from fibreCentreVertexNormalization k]
      exact Pi.single_eq_of_ne jk _
    rw [←h] at mem
    change X j ∈ fibreCentreSurfaceIdeal (v j) at mem
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X] at mem
    exact one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) j 1 (0 : Fin 4 → ℂ)).symm.trans mem)
  have bound : weight (P j) + weight (P k) ≤ 3 := by
    have subset : ({P j,P k} : Finset _) ⊆ T := by
      intro Q hQ
      rw [mem_insert,mem_singleton] at hQ
      rcases hQ with rfl|rfl
      · exact inT j hj
      · exact inT k hk
    have sum := sum_le_sum_of_subset_of_nonneg subset
      (fun p hp _ => conePairLocalEulerNonneg J g f p (minOfMem p hp))
    change (∑ p ∈ ({P j,P k} : Finset _),weight p) ≤ ∑ p ∈ T,weight p at sum
    rw [sum_pair ne,show (∑ p ∈ T,weight p) = 3 from total] at sum
    exact sum
  have degree := (doubleOrbitLeftProjection D full mixed rows).2
  rw [left] at degree
  obtain ⟨dim,_⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 4 (by decide) degree
  have result (a : Fin 5) (ha : a ∈ U) := fibreCentreClosedChartMultiplicity J hom dim a 0 (on a) g f hg hf
    (tripleFibreHyperplane_notMem D full I s 0) (minOfMem _ (inT a ha))
  obtain ⟨jpos,jreg⟩ := result j hj
  obtain ⟨kpos,kreg⟩ := result k hk
  change 1 ≤ weight (P j) at jpos
  change 1 ≤ weight (P k) at kpos
  by_cases one : weight (P j) = 1
  · exact ⟨j,jreg one⟩
  · exact ⟨k,kreg (by change weight (P k) = 1; omega)⟩

/-- The five closed coordinate vertices of the actual quartic left image
have regular, normal local rings of dimension two. -/
theorem quarticLeftVerticesRegular {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    let J := fibreCentreSurfaceIdeal D.a
    let on := quarticLeftVertexChartContains D full mixed left right rows
    let point (j : Fin 5) := fibreCentreClosedChartPoint (J.map (TauCeti.dehomogenize (R := ℂ) j).toRingHom) 0
      (on j)
    ∀ j : Fin 5, let R := Localization.AtPrime (point j).asIdeal
      IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R := by
  intro J on point
  obtain ⟨p,regular⟩ := quarticVertexRegularExists D full mixed left right rows
  obtain ⟨ρ,σ,τ,π,shift,coef,_,act⟩ := branchFiveCycle D
  let R (j : Fin 5) := Localization.AtPrime (point j).asIdeal
  let reg (j : Fin 5) := IsRegularLocalRing (R j) ∧ ringKrullDim (R j) = 2 ∧ IsIntegrallyClosed (R j)
  have step (j : Fin 5) (haveReg : reg j) : reg (π j) := by
    obtain ⟨E⟩ := fibreCentreVertexLocalTransport D.a σ.toRingEquiv τ π coef (fun i => (act i).2.1)
      (fun i => (D.unitCoords i).1) j (on j) (on (π j))
    let E' : R j ≃+* R (π j) := E
    have sameDim := ringKrullDim_eq_of_ringEquiv (R := R j) (S := R (π j)) E'
    exact ⟨@IsRegularLocalRing.of_ringEquiv (R j) _ haveReg.1 (R (π j)) _ E',sameDim.symm.trans haveReg.2.1,
      @IsIntegrallyClosed.of_equiv (R j) (R (π j)) _ _ E' haveReg.2.2⟩
  let q := ρ.symm p
  have orbit (n : ℕ) : reg (ρ (q+(n : Fin 5))) := by
    induction n with
    | zero => simpa [q] using (show reg p from regular)
    | succ n ih => simpa only [shift,Nat.cast_succ,add_assoc] using step _ ih
  intro j
  let t := ρ.symm j-q
  have atJ : ρ (q+(t.val : Fin 5)) = j := by simp [t,add_sub_cancel]
  simpa only [atJ] using orbit t.val

end
end SquareFreeQuintic
