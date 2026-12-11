/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneDoubleCoverProjection
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricRightProjectionDegree
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearHilbert
import Mathlib.Tactic

/-! At a positive-left-degree prime of the plane cover, at most one left coordinate vanishes. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Submodule
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- On the actual plane image, every point with two zero coordinates is
algebraic after fixing any live pivot to one. -/
theorem planeDoubleCoverDoubleZeroAlgebraic {K E : Type} [Field K] [Algebra ℂ K] [Field E] [Algebra ℂ E]
    (D : Branch K) (full : fullProjections D 2) (plane : projectedDegree D.a 2 1)
    (w : Fin 5 → E) (p i j : Fin 5) (one : w p = 1) (apart : i ≠ j)
    (on : fibreCentreSurfaceIdeal D.a ≤ fibreCentreSurfaceIdeal w) (wi : w i = 0) (wj : w j = 0) :
    ∀ k, IsAlgebraic ℂ (w k) := by
  have pi : p ≠ i := fun h => one_ne_zero (one.symm.trans (by simpa [h] using wi))
  have pj : p ≠ j := fun h => one_ne_zero (one.symm.trans (by simpa [h] using wj))
  let coords : Fin 3 → Fin 5 := ![p,i,j]
  have injective : Function.Injective coords := by
    intro x y xy
    fin_cases x <;> fin_cases y <;> simp_all [coords,Ne.symm pi,Ne.symm pj,Ne.symm apart]
  let I : Fin 3 ↪ Fin 5 := ⟨coords,injective⟩
  let A := MvPolynomial (Fin 5) ℂ
  intro k
  have inside : D.a k ∈ span ℂ (Set.range (D.a ∘ I)) := by
    rw [(planeDoubleCoverLeftSpan D full plane).2 I]
    exact subset_span (Set.mem_range_self k)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := D.a ∘ I)).mp inside
  let F : A := (∑ t, C (c t)*X (I t))-X k
  have hom : F.IsHomogeneous 1 :=
    (IsHomogeneous.sum _ _ 1 (fun t _ => isHomogeneous_C_mul_X (c t) (I t))).sub (isHomogeneous_X ℂ k)
  have zero : aeval D.a F = 0 := by
    simpa [F,Function.comp_def,Algebra.smul_def] using sub_eq_zero.mpr hc
  have atPoint := (fibreCentreSurfaceEquation w F hom).mp (on ((fibreCentreSurfaceEquation D.a F hom).mpr zero))
  have cp : w (I 0) = 1 := one
  have ci : w (I 1) = 0 := wi
  have cj : w (I 2) = 0 := wj
  have val : algebraMap ℂ E (c 0) = w k := by
    simpa [F,Fin.sum_univ_three,cp,ci,cj,sub_eq_zero] using atPoint
  rw [←val]
  exact isAlgebraic_algebraMap _

/-- On the branch cone of the plane cover, two left zero coordinates
force the vanishing of the left Hilbert coefficient. -/
theorem planeTimeNoSecondLeftZero {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (plane : projectedDegree D.a 2 1)
    (P : Ideal (BiPoly 5)) [P.IsPrime] (hom : P.IsHomogeneous (coneDegreeSpace 5))
    (contains : RingHom.ker (coneScaleEval D.a D.b) ≤ P) {l r : ℕ}
    (linear : coneLinearHilbert P l r) (pos : 0<l) (i j : Fin 5) (hi : X (.inl i) ∈ P) (hj : X (.inl j) ∈ P) : i=j := by
  by_contra apart
  let E := FractionRing (BiPoly 5 ⧸ P)
  let ev : BiPoly 5 →ₐ[ℂ] E := (IsScalarTower.toAlgHom ℂ (BiPoly 5 ⧸ P) E).comp (Ideal.Quotient.mkₐ ℂ P)
  let x (i : Fin 5) := ev (X (.inl i))
  let y (i : Fin 5) := ev (X (.inr i))
  have eq := normalizedOrRawPrimePoint P hom
  change RingHom.ker (coneScaleEval x y) = P at eq
  have val {i : Fin 5} : x i = 0 ↔ X (.inl i) ∈ P := by
    change algebraMap (BiPoly 5 ⧸ P) E (Ideal.Quotient.mk P _) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (BiPoly 5 ⧸ P) E),Ideal.Quotient.eq_zero_iff_mem]
  have live : ∃ p, x p ≠ 0 := by
    contrapose! pos
    exact (leftDegreeZeroOnMissingBlock linear (Or.inl (fun k => val.mp (pos k)))).le
  obtain ⟨p,hp⟩ := live
  let w (i : Fin 5) := x i/x p
  have on := branchLeftEquationsAtConePrime D P contains p hp
  have alg := planeDoubleCoverDoubleZeroAlgebraic D full plane w p i j (div_self hp) apart
    on (by simp [w,val.mpr hi]) (by simp [w,val.mpr hj])
  exact pos.ne' (constantLeftRatios x y p hp alg (eq ▸ linear))

open Classical in
/-- On the actual plane double cover. Each paired triple has k=1 and
s=2, so its right section gives the stated left-degree lower bound. -/
theorem planeDoubleCoverTimeDegreesWithRightBound {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (plane : projectedDegree D.a 2 1)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
      (let J := branchTimeSectionIdeal D z
       let w (p : PrimeSpectrum (BiPoly 5)) :=
         (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
       let fixed := ∑ p ∈ coneMinimalComponents J with branchTimeBase D ≤ p.asIdeal, w p
       let moving := ∑ p ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ p.asIdeal, w p
       fixed = 5*c ∧ 5*c+moving = 4+d 1 ∧ moving = 4+d 1-5*c) ∧
      ∀ (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3}, 0<s → sectionEquation D I P l s →
        l+4+2*c ≤ d 1 ∧ 2*l ≤ d 2 := by
  obtain ⟨bad,c,finite,formula⟩ := branchTimeDegreesWithRightBound D full
    (planeTimeNoSecondLeftZero D full plane) mixed endPoint
  refine ⟨bad,c,finite,fun z hz => ?_⟩
  obtain ⟨coords,cycle,project⟩ := formula z hz
  refine ⟨coords,cycle,fun I l s P hs row => ?_⟩
  obtain ⟨s₂,field⟩ := planeDoubleCoverProjection D full mixed endPoint plane I hs row
  have k₁ := IntermediateField.finrank_eq_one_iff_eq_top.mpr field
  have left := project I row
  have right := (surfaceProjectionIntersectionBounds D I full mixed row).2.1
  simpa only [k₁,s₂,one_mul] using And.intro left right

end
end SquareFreeQuintic
