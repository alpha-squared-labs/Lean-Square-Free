/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPencilOrder
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
import Mathlib.Tactic

/-! The support and ideal containment for the fixed divisor. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial OAI.QuarticPowerFree IsLocalRing
noncomputable section

local notation "A" => MvPolynomial (Fin 5) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem algebraicOfConeDimensionOne {E : Type} [Field E] [Algebra ℂ E]
    (w : Fin 5 → E) (p : Fin 5) (one : w p = 1)
    (dim : affineDimension (fibreCentreSurfaceIdeal w) ≤ 1) :
    ∀ k, IsAlgebraic ℂ (w k) := by
  let P := fibreCentreSurfaceIdeal w
  let ev : A →ₐ[ℂ] E := aeval w
  let Q := RingHom.ker ev.toRingHom
  let _ : Q.IsPrime := RingHom.ker_isPrime _
  have dimP : affineDimension P ≤ 1 := dim
  have incl : P ≤ Q := by
    intro F fP
    change aeval w F = 0
    rw [← sum_homogeneousComponent F, map_sum]
    exact sum_eq_zero fun n _ => (componentCriterion w F).mp fP n
  have proper : P < Q := by
    refine lt_of_le_of_ne incl (fun eq => ?_)
    have mem : X p-1 ∈ P := eq ▸ (show X p-1 ∈ Q by
      change aeval w (X p-1 : A) = 0
      simp [one])
    have impossible := (componentCriterion w (X p-1)).mp mem 0
    simp [homogeneousComponent_zero, coeff_X] at impossible
  have zero : affineDimension Q = 0 := by
    by_cases h : affineDimension P = 0
    · exact Nat.eq_zero_of_le_zero ((fibreCentreQuotientDimension incl).trans_eq h)
    · exact Nat.eq_zero_of_le_zero (affineDimension_lt_of_lt (h := 0) P Q proper (by omega))
  have rank := hilbert_natDegree_eq_trdeg Q _ (coordinateHilbert_eventually Q)
  change (affineDimension Q : Cardinal) = Algebra.trdeg ℂ (A ⧸ Q) at rank
  rw [zero, Nat.cast_zero] at rank
  have alg := trdeg_eq_zero_iff.mp rank.symm
  have kill (F : A) (hF : F ∈ Q) : ev F = 0 := hF
  let v := Ideal.Quotient.liftₐ Q ev kill
  intro k
  have h := (alg.1 (Ideal.Quotient.mk Q (X k))).algHom v
  have value : v (Ideal.Quotient.mk Q (X k)) = w k := by
    change aeval w (X k : A) = w k
    exact aeval_X w k
  exact value ▸ h

/-- Over any extension field, a normalized point with two vanishing
coordinates on the actual quadric has only algebraic coordinates. -/
theorem quadricLeftDoubleZeroAlgebraic (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) {E : Type} [Field E] [Algebra ℂ E]
    (w : Fin 5 → E) (p i j : Fin 5) (one : w p = 1) (apart : i ≠ j)
    (on : fibreCentreSurfaceIdeal D.a ≤ fibreCentreSurfaceIdeal w) (wi : w i = 0) (wj : w j = 0) :
    ∀ k, IsAlgebraic ℂ (w k) := by
  have cut : fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j} ≤ fibreCentreSurfaceIdeal w := by
    apply sup_le on
    refine Ideal.span_le.mpr ?_
    intro F hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact (fibreCentreSurfaceEquation w _ (isHomogeneous_X ℂ i)).mpr ((aeval_X _ i).trans wi)
    · exact (fibreCentreSurfaceEquation w _ (isHomogeneous_X ℂ j)).mpr ((aeval_X _ j).trans wj)
  exact algebraicOfConeDimensionOne w p one
    ((fibreCentreQuotientDimension cut).trans (quadricLeftNoCommonCoordinateCurve D full degree i j apart))

/-- At a positive left-degree centre of a local chart, the time pencil
can have a fixed part only along a single left coordinate section.
For every triple omitting that coordinate, the restricted right base
ideal lies in the time base ideal. This is the local inequality. -/
theorem quadricLeftFixedPartAtCurve (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (p q : Fin 5) (f : R →ₐ[ℂ] K) (injective : Function.Injective f)
    (x y : Fin 5 → R) (xp : x p = 1) (yq : y q = 1)
    (left : ∀ i, f (x i) = D.a i / D.a p) (right : ∀ i, f (y i) = D.b i / D.b q)
    (curve : ∃ i, Transcendental ℂ (residue R (x i))) :
    ∃ N L : R, f L ≠ 0 ∧ f N = D.n * f L ∧
      (∀ i, N - algebraMap ℂ R (D.θ i) * L = x i ^ 2 * y i) ∧
      let C := Ideal.span ({N,L} : Set R)
      C ≠ ⊤ → ¬ IsUnit (x q) ∧ (∀ i, i ≠ q → IsUnit (x i)) ∧
        ∀ I : Fin 3 ↪ Fin 5, q ∉ Set.range I → Ideal.span (Set.range (y ∘ I)) ≤ C := by
  obtain ⟨N, L, live, ratio, equations⟩ :=
    cubicCommonPairedPencil D full.2.2.2 p q f injective x y left right
  let w (i : Fin 5) := residue R (x i)
  let red : R →ₐ[ℂ] ResidueField R := IsScalarTower.toAlgHom ℂ R _
  have on : fibreCentreSurfaceIdeal D.a ≤ fibreCentreSurfaceIdeal w := by
    intro F van
    apply (componentCriterion w F).mpr
    intro n
    let G := homogeneousComponent n F
    have hom : G.IsHomogeneous n := homogeneousComponent_isHomogeneous n F
    have gen : aeval D.a G = 0 := (componentCriterion D.a F).mp van n
    have zero : aeval x G = 0 := by
      apply injective.eq_iff.mp
      have coordinates : (fun i => f (x i)) = (D.a p)⁻¹ • D.a := by
        funext i
        simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using left i
      rw [comp_aeval_apply, coordinates, hom.aeval_smul_of_algebra, gen, smul_zero, map_zero]
    change aeval (fun i => red (x i)) G = 0
    rw [← comp_aeval_apply, zero, map_zero]
  refine ⟨N, L, live, ratio, equations, ?_⟩
  dsimp only
  let C := Ideal.span ({N,L} : Set R)
  change C ≠ ⊤ → _
  intro proper
  have products (i : Fin 5) : x i ^ 2 * y i ∈ C := by
    rw [← equations]
    exact C.sub_mem (Ideal.subset_span (by simp))
      (C.mul_mem_left _ (Ideal.subset_span (by simp)))
  have small : ¬ IsUnit (x q) := by
    intro unit
    exact proper (C.eq_top_of_isUnit_mem (products q) ((unit.pow 2).mul (yq ▸ isUnit_one)))
  have unit (i : Fin 5) (iq : i ≠ q) : IsUnit (x i) := by
    by_contra other
    have wq : w q = 0 := (residue_eq_zero_iff _).mpr (not_not.mp (notMem_maximalIdeal.not.mpr small))
    have wi : w i = 0 := (residue_eq_zero_iff _).mpr (not_not.mp (notMem_maximalIdeal.not.mpr other))
    have wp : w p = 1 := by simp [w, xp]
    obtain ⟨j, tr⟩ := curve
    exact tr (quadricLeftDoubleZeroAlgebraic D full degree w p i q wp iq on wi wq j)
  refine ⟨small, unit, fun I off => Ideal.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (C.unit_mul_mem_iff_mem ((unit (I i) (fun e => off ⟨i,e⟩)).pow 2)).mp (products (I i))

end
end SquareFreeQuintic
