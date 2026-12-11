/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricPencilFixedPart
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import Mathlib.Tactic

/-! The scheme-theoretic time section and its left degree. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The two homogeneous forms defining the actual time pencil. -/
def branchTimePencil (θ : Fin 5 → ℂ) : BiPoly 5 × BiPoly 5 :=
  let L := C (θ 1-θ 0)⁻¹*(productCoordinate 0-productCoordinate 1)
  (productCoordinate 0+C (θ 0)*L,L)

def branchTimeSection (θ : Fin 5 → ℂ) (z : ℂ) : BiPoly 5 :=
  (branchTimePencil θ).1 - C z*(branchTimePencil θ).2

theorem branchTimeSectionHomogeneous (θ : Fin 5 → ℂ) (z : ℂ) :
    branchTimeSection θ z ∈ coneDegreeSpace 5 (2,1) := by
  have p (i : Fin 5) : productCoordinate i ∈ coneDegreeSpace 5 (2,1) := by
    have l := isWeightedHomogeneous_X ℂ (coneBlockWeight (h := 5)) (.inl i)
    have r := isWeightedHomogeneous_X ℂ (coneBlockWeight (h := 5)) (.inr i)
    simpa [productCoordinate,coneBlockWeight,Prod.smul_mk] using (l.pow 2).mul r
  have mulC (c : ℂ) (P : BiPoly 5) (h : P ∈ coneDegreeSpace 5 (2,1)) :
      C c*P ∈ coneDegreeSpace 5 (2,1) := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (coneDegreeSpace 5 (2,1)).smul_mem c h
  have denom : (branchTimePencil θ).2 ∈ coneDegreeSpace 5 (2,1) :=
    mulC _ _ ((coneDegreeSpace 5 (2,1)).sub_mem (p 0) (p 1))
  have numer : (branchTimePencil θ).1 ∈ coneDegreeSpace 5 (2,1) :=
    (coneDegreeSpace 5 (2,1)).add_mem (p 0) (mulC _ _ denom)
  exact (coneDegreeSpace 5 (2,1)).sub_mem numer (mulC _ _ denom)

/-- The normalized homogeneous form evaluates to a nonzero scalar times
the two scale variables at every finite value of the time parameter. -/
theorem branchTimeSectionValue (D : Branch K) (time : Transcendental ℂ D.n) (z : ℂ) :
    coneScaleEval D.a D.b (branchTimeSection D.θ z) =
      C ((D.n - algebraMap ℂ K z)/(D.n - algebraMap ℂ K (D.θ 0))) *
        ((X false : MvPolynomial Bool K)^2*X true) := by
  let Q := D.n - algebraMap ℂ K (D.θ 0)
  have live : Q ≠ 0 := sub_ne_zero.mpr (fun h => time (h.symm ▸ isAlgebraic_algebraMap _))
  let a := algebraMap ℂ K
  let E := coneScaleEval D.a D.b
  let V := (X false : MvPolynomial Bool K)^2*X true
  have evalConstant (c : ℂ) : E (C c) = C (a c) := by simp [E,coneScaleEval,a]
  have evalLeft (i : Fin 5) : E (X (.inl i)) = C (D.a i)*X false := by simp [E,coneScaleEval]
  have evalRight (i : Fin 5) : E (X (.inr i)) = C (D.b i)*X true := by simp [E,coneScaleEval]
  have product (i : Fin 5) : E (productCoordinate i) = C ((D.n-a (D.θ i))/Q)*V := by
    have ratio : D.a i^2*D.b i = (D.n-a (D.θ i))/Q := by
      apply (eq_div_iff live).mpr
      rw [mul_comm _ Q,←mul_assoc]
      exact D.incidence i
    rw [productCoordinate,map_mul,map_pow,evalLeft,evalRight,←ratio,map_mul,map_pow]
    dsimp only [V]; ring
  let δ := D.θ 1-D.θ 0
  have δ0 : δ ≠ 0 := sub_ne_zero.mpr (D.distinct.ne (by decide))
  have slope : E (branchTimePencil D.θ).2 = C Q⁻¹*V := by
    change E (C δ⁻¹ * (productCoordinate 0-productCoordinate 1)) = _
    have diff : (D.n-a (D.θ 0))/Q-(D.n-a (D.θ 1))/Q = a δ*Q⁻¹ := by
      dsimp only [δ]
      rw [map_sub]
      ring
    rw [map_mul,map_sub,product,product,←sub_mul,←map_sub,diff,evalConstant]
    calc
      _ = C (a δ⁻¹*(a δ*Q⁻¹))*V := by simp only [map_mul]; ring
      _ = _ := by
        have coeff : a δ⁻¹*(a δ*Q⁻¹) = Q⁻¹ := by
          rw [←mul_assoc,←map_mul a,inv_mul_cancel₀ δ0,map_one,one_mul]
        rw [coeff]
  change E ((productCoordinate 0+C (D.θ 0)*(branchTimePencil D.θ).2) -
    C z*(branchTimePencil D.θ).2) = _
  simp only [map_sub,map_add,map_mul,product,evalConstant,slope]
  calc
    _ = C ((D.n-a (D.θ 0))/Q + a (D.θ 0)*Q⁻¹ - a z*Q⁻¹)*V := by
      simp only [map_sub,map_add,map_mul]
      ring
    _ = _ := by
      have coeff : (D.n-a (D.θ 0))/Q + a (D.θ 0)*Q⁻¹ - a z*Q⁻¹ = (D.n-a z)/Q := by
        rw [div_eq_mul_inv,div_eq_mul_inv]; ring
      rw [coeff]

theorem branchTimeSectionLive (D : Branch K) (time : Transcendental ℂ D.n) (z : ℂ) :
    coneScaleEval D.a D.b (branchTimeSection D.θ z) ≠ 0 := by
  rw [branchTimeSectionValue D time z]
  have h (c : ℂ) : D.n-algebraMap ℂ K c ≠ 0 :=
    sub_ne_zero.mpr (fun eqn => time (eqn.symm ▸ isAlgebraic_algebraMap c))
  exact mul_ne_zero (by simp [div_ne_zero (h z) (h (D.θ 0))])
    (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _))

/-- The product coordinate at every root is the corresponding member
of the pencil in the actual bihomogeneous quotient. -/
theorem branchTimeSectionAtRoot (D : Branch K) (time : Transcendental ℂ D.n) (i : Fin 5) :
    branchTimeSection D.θ (D.θ i)-productCoordinate i ∈ RingHom.ker (coneScaleEval D.a D.b) := by
  have live : D.n-algebraMap ℂ K (D.θ 0) ≠ 0 :=
    sub_ne_zero.mpr (fun h => time (h.symm ▸ isAlgebraic_algebraMap _))
  have ratio : D.a i^2*D.b i = (D.n-algebraMap ℂ K (D.θ i))/(D.n-algebraMap ℂ K (D.θ 0)) := by
    apply (eq_div_iff live).mpr
    rw [mul_comm _ (D.n-algebraMap ℂ K (D.θ 0)),←mul_assoc]
    exact D.incidence i
  change coneScaleEval D.a D.b (branchTimeSection D.θ (D.θ i)-productCoordinate i)=0
  rw [map_sub,branchTimeSectionValue D time,sub_eq_zero,← ratio]
  rw [productCoordinate,map_mul,map_pow]
  simp only [coneScaleEval,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,map_mul,map_pow]
  ring

/-- Before subtracting the base components, the time section
has left coefficient 2e+h and right coefficient 2h+d. -/
theorem branchTimeSectionDegrees (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) :
    let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {branchTimeSection D.θ z}
    coneLinearDegrees J = (2*d 0+d 1, 2*d 1+d 2) := by
  exact coneLinearDegreesOfHilbert (by
    simpa only [one_mul] using branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 _
      (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z))

end
end SquareFreeQuintic
