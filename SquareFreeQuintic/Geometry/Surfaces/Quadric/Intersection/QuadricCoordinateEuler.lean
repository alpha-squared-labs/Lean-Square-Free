/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricPairSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicQuadraticCentreLocal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
import Mathlib.Tactic

/-! The two units of a coordinate-pair section at actual quadric points. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 5) ℂ

private theorem quadricPointInCoordinateCut {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (w : V) (nz : w ≠ 0) (on : fibreCentreOnProjectedSurface D.a w)
    (i j : Fin 5) (wi : w i = 0) (wj : w j = 0) :
    let P := fibreCentreSurfaceIdeal w
    (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) ≤ P ∧
      affineDimension P = 1 ∧ affineDegree P = 1 := by
  intro P
  have inLeft := (fibreCentreConePointIdeal _ (fibreCentreSurfaceHomogeneous D.a) w).mpr
    ((surfaceConePoints D.a w).mpr on)
  refine ⟨sup_le inLeft (Ideal.span_le.mpr ?_),fibreCentrePointConeDegree w nz⟩
  intro f h
  rcases h with rfl | rfl
  · exact (fibreCentreSurfaceEquation w _ (isHomogeneous_X ℂ i)).mpr ((aeval_X _ i).trans wi)
  · exact (fibreCentreSurfaceEquation w _ (isHomogeneous_X ℂ j)).mpr ((aeval_X _ j).trans wj)

private theorem twoLocalMultiplicitiesOfDegreeTwo {ι : Type*} (T : Finset ι)
    (u : ι → ℤ) (v : ι → ℚ) (p q : ι) (separate : p ≠ q) (hp : p ∈ T) (hq : q ∈ T)
    (up : 1 ≤ u p) (uq : 1 ≤ u q) (vp : v p = 1) (vq : v q = 1)
    (nonnegU : ∀ t ∈ T, 0 ≤ u t) (nonnegV : ∀ t ∈ T, 0 ≤ v t)
    (sum : ∑ t ∈ T, (u t : ℚ) * v t = 2) : u p = 1 ∧ u q = 1 := by
  classical
  have includes : ({p,q} : Finset ι) ⊆ T := by
    intro t mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact hp
    · exact hq
  have bound := sum_le_sum_of_subset_of_nonneg includes (f := fun t => (u t : ℚ) * v t)
    (fun t ht _ => mul_nonneg (by exact_mod_cast nonnegU t ht) (nonnegV t ht))
  rw [sum_pair separate,vp,vq,mul_one,mul_one,sum] at bound
  have cap : u p + u q ≤ 2 := by exact_mod_cast bound
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- If two distinct actual points are in the same coordinate-pair cut,
that cut has local intersection multiplicity one at each point. -/
theorem quadricCoordinatePairTwoPoints {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (i j : Fin 5) (apart : i ≠ j)
    (w z : V) (wn : w ≠ 0) (zn : z ≠ 0) (distinct : fibreCentreSurfaceIdeal w ≠ fibreCentreSurfaceIdeal z)
    (won : fibreCentreOnProjectedSurface D.a w) (zon : fibreCentreOnProjectedSurface D.a z)
    (wi : w i = 0) (wj : w j = 0) (zi : z i = 0) (zj : z j = 0) :
    let J := fibreCentreSurfaceIdeal D.a
    let p : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal w,inferInstance⟩
    let q : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal z,inferInstance⟩
    conePairLocalEuler J (X i) (X j) p = 1 ∧ conePairLocalEuler J (X i) (X j) q = 1 := by
  intro J p q
  let g : A := X i
  let f : A := X j
  let u (t : PrimeSpectrum A) := conePairLocalEuler J g f t
  let N := J ⊔ Ideal.span {g,f}
  obtain ⟨dim, T, inT, pos, sum⟩ := quadricLeftCoordinatePairDegree D full degree i j apart
  change affineDimension N = 1 at dim
  have dJ := (fibreCentreProjectedConeDegree D.a D.normalized.1 2 (by decide) degree).1
  have hom := fibreCentreSurfaceHomogeneous D.a
  have gn : g ∉ J := by
    change X i ∉ fibreCentreSurfaceIdeal D.a
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),aeval_X]
    exact (D.unitCoords i).1
  let _ : J.IsPrime := fibreCentreSurfacePrime D.a
  have component (v : V) (vn : v ≠ 0) (von : fibreCentreOnProjectedSurface D.a v)
      (vi : v i = 0) (vj : v j = 0) :
      let t : PrimeSpectrum A := ⟨fibreCentreSurfaceIdeal v,inferInstance⟩
      t ∈ T ∧ 1 ≤ u t ∧ affineDegree t.asIdeal = 1 := by
    intro t
    obtain ⟨incl, degree, weight⟩ := quadricPointInCoordinateCut D v vn von i j vi vj
    have minimal : t.asIdeal ∈ N.minimalPrimes := topMinimal (p := t) (h := 0) dim incl degree
    have mult : 1 ≤ u t := pointCutEulerPositive J hom dJ g f (isHomogeneous_X ℂ i)
      (isHomogeneous_X ℂ j) gn v vn ((surfaceConePoints D.a v).mpr von) minimal
    exact ⟨(inT t).mpr ⟨incl,degree⟩,mult,weight⟩
  obtain ⟨pp,up,pdeg⟩ := component w wn won wi wj
  obtain ⟨qq,uq,qdeg⟩ := component z zn zon zi zj
  have sep : p ≠ q := fun eq => distinct (congrArg PrimeSpectrum.asIdeal eq)
  have nonneg (t : PrimeSpectrum A) (_ : t ∈ T) : 0 ≤ affineDegree t.asIdeal :=
    zero_le_one.trans (one_le_affineDegree t.asIdeal t.isPrime.ne_top)
  exact twoLocalMultiplicitiesOfDegreeTwo T u (fun t => affineDegree t.asIdeal) p q sep pp qq
    up uq pdeg qdeg pos nonneg sum

/-- On the occupied pentagon, the adjacent coordinate-pair cuts spend
one unit at each of their two centers. The two points are distinct on
the actual quadric because their omitted supports differ. -/
theorem quadricAdjacentCoordinateCentreOrders {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (c : Fin 5 → ℂ)
    (live : ∀ i, c i ≠ 0) (ρ : Equiv.Perm (Fin 5))
    (on : ∀ i, fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ (i+1))))
    (i : Fin 5) :
    let a := ρ i
    let b := ρ (i+1)
    let J := fibreCentreSurfaceIdeal D.a
    let w := quadricLeftCentre c (ρ (i+2)) (ρ (i+3))
    let z := quadricLeftCentre c (ρ (i+3)) (ρ (i+4))
    conePairLocalEuler J (X a) (X b) ⟨fibreCentreSurfaceIdeal w,inferInstance⟩ = 1 ∧
    conePairLocalEuler J (X a) (X b) ⟨fibreCentreSurfaceIdeal z,inferInstance⟩ = 1 := by
  intro a b J w z
  have neq (j k : Fin 5) (h : j ≠ k) : ρ (i+j) ≠ ρ (i+k) :=
    ρ.injective.ne (fun eq => h (add_left_cancel eq))
  have ab : a ≠ b := by simpa only [a,b,add_zero] using neq 0 1 (by decide)
  have wp : w (ρ (i+2)) ≠ 0 := by
    rw [show w (ρ (i+2)) = (c (ρ (i+2)))⁻¹ from (leftCentreAt c (neq 2 3 (by decide))).1]
    exact inv_ne_zero (live _)
  have zp : z (ρ (i+3)) ≠ 0 := by
    rw [show z (ρ (i+3)) = (c (ρ (i+3)))⁻¹ from (leftCentreAt c (neq 3 4 (by decide))).1]
    exact inv_ne_zero (live _)
  have wOn : fibreCentreOnProjectedSurface D.a w := by
    have hit := on (i+2)
    rw [show i+2+1=i+3 by fin_cases i <;> decide] at hit
    exact hit
  have zOn : fibreCentreOnProjectedSurface D.a z := by
    have hit := on (i+3)
    rw [show i+3+1=i+4 by fin_cases i <;> decide] at hit
    exact hit
  have wa : w a = 0 := leftCentreOff c (by simpa only [a,add_zero] using neq 0 2 (by decide)) (by simpa only [a,add_zero] using neq 0 3 (by decide))
  have wb : w b = 0 := leftCentreOff c (neq 1 2 (by decide)) (neq 1 3 (by decide))
  have za : z a = 0 := leftCentreOff c (by simpa only [a,add_zero] using neq 0 3 (by decide)) (by simpa only [a,add_zero] using neq 0 4 (by decide))
  have zb : z b = 0 := leftCentreOff c (neq 1 3 (by decide)) (neq 1 4 (by decide))
  have sep : fibreCentreSurfaceIdeal w ≠ fibreCentreSurfaceIdeal z := by
    intro eq
    let p := ρ (i+2)
    have zp₀ : z p = 0 := leftCentreOff c (neq 2 3 (by decide)) (neq 2 4 (by decide))
    have zm : X p ∈ fibreCentreSurfaceIdeal z :=
      (fibreCentreSurfaceEquation z _ (isHomogeneous_X ℂ p)).mpr ((aeval_X _ p).trans zp₀)
    rw [←eq,fibreCentreSurfaceEquation w _ (isHomogeneous_X ℂ p),aeval_X] at zm
    exact wp zm
  exact quadricCoordinatePairTwoPoints D full degree a b ab w z
    (fun h => wp (congrFun h _)) (fun h => zp (congrFun h _)) sep wOn zOn wa wb za zb

end
end SquareFreeQuintic
