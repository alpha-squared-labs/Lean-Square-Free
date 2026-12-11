/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonRightSupport
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonTimeRatio
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
import Mathlib.Tactic

/-! Local regularity of the time ratio at a common-line prime. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The three-factor plane section gives divisibility in any affine
coordinate algebra of the actual cubic. -/
theorem cubicCommonPlaneFactorMem {R : Type} [CommRing R] [Algebra ℂ R]
    (e r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (r 3) ≠ 0)
    (F : MvPolynomial (Fin 4) ℂ) (A B : ℂ)
    (formula : ∀ w : Fin 5 → ℂ, w (r 0) = 0 → (∑ i, c i * w i = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        w (r 1) * w (r 4) * (A * w (r 2) + B * w (r 3)))
    (x : Fin 5 → R) (linear : ∑ i, algebraMap ℂ R (c i) * x i = 0)
    (cubic : aeval (x ∘ cubicCommonPlaneCoordinates e) F = 0) :
    x (r 1) * x (r 4) * (algebraMap ℂ R A * x (r 2) + algebraMap ℂ R B * x (r 3))
      ∈ Ideal.span {x (r 0)} := by
  let J : Ideal R := Ideal.span {x (r 0)}
  let π := Ideal.Quotient.mkₐ ℂ J
  have rel : ∑ i, algebraMap ℂ (R ⧸ J) (c i) * (π ∘ x) i = 0 := by
    simpa only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero]
      using congrArg π linear
  have factor := cubicCommonPlaneRestriction (R := R ⧸ J) e r c live F A B formula (π ∘ x)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) rel
  have vanish : aeval ((π ∘ x) ∘ cubicCommonPlaneCoordinates e) F = 0 :=
    (comp_aeval_apply (f := x ∘ cubicCommonPlaneCoordinates e) π F).symm.trans
      (by rw [cubic, map_zero])
  rw [vanish] at factor
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  simpa only [map_mul, map_add, AlgHom.commutes, Function.comp_apply] using factor.symm

set_option maxHeartbeats 1200000 in
/-- When a height-one chart lies over a common line, its own two
coordinate zeros and plane equation give the normal parameter. The
time ratio is regular whenever the denominator has the exact order two. -/
theorem cubicCommonTimeRatioAtCommonPrime (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsScalarTower ℂ R K] [IsFractionRing R K]
    (x : Fin 5 → R) (p : Fin 5) (xp : x p = 1)
    (ratios : ∀ i, algebraMap R K (x i) = D.a i / D.a p)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (linear : ∑ i, algebraMap ℂ R (c i) * x i = 0)
    (trans : ∃ i, Transcendental ℂ (residue R (x i)))
    (i j k : Fin 5) (before : k ≠ j-1) (A B : ℂ) (bnz : B ≠ 0) :
    let r := cubicCommonRotation e k
    (∀ t, x t ∈ maximalIdeal R ↔ t = r 0 ∨ t = r 1) →
    maximalIdeal R = Ideal.span {x (r 0), x (r 1)} →
    x (r 1) * x (r 4) * (algebraMap ℂ R A * x (r 2) + algebraMap ℂ R B * x (r 3))
      ∈ Ideal.span {x (r 0)} →
    cubicTimeRatio D (e i) (e j) ∈ (algebraMap R K).range := by
  classical
  intro r support parameters factor
  let m := maximalIdeal R
  let red := IsScalarTower.toAlgHom ℂ R (ResidueField R)
  have live₄ : x (r 4) ∉ m := (support _).not.mpr (not_or.mpr
    ⟨r.injective.ne (by decide), r.injective.ne (by decide)⟩)
  let u := (notMem_maximalIdeal.mp live₄).unit
  have uval : (u : R) = x (r 4) := IsUnit.unit_spec _
  let w (t : Fin 5) := x t * (↑u⁻¹ : R)
  have wp : w (r 4) = 1 := Units.mul_inv_of_eq uval
  have wvalues (t : Fin 5) : algebraMap R K (w t) = D.a t / D.a (r 4) := by
    dsimp only [w]
    rw [map_mul, map_units_inv, uval, ratios, ratios, ← div_eq_mul_inv,
      div_div_div_cancel_right₀ (D.unitCoords p).1]
  have wrel : ∑ t, algebraMap ℂ R (c t) * w t = 0 := by
    simp_rw [w, ← mul_assoc]
    rw [← sum_mul, linear, zero_mul]
  have wsupport (t : Fin 5) : w t ∈ m ↔ t = r 0 ∨ t = r 1 :=
    (m.mul_unit_mem_iff_mem u⁻¹.isUnit).trans (support t)
  have tr : ∃ t, Transcendental ℂ (red (w t)) := by
    by_contra! h
    have alg (j : Fin 5) : IsAlgebraic ℂ (red (w j)) := Classical.not_not.mp (h j)
    obtain ⟨t, ht⟩ := trans
    obtain ⟨a, ha⟩ := algebraicComplexScalar (alg t)
    obtain ⟨b, hb⟩ := algebraicComplexScalar (alg p)
    apply ht
    have v : red (x t) = red (w t) / red (w p) := by
      have nz : red (↑u⁻¹ : R) ≠ 0 := (u⁻¹.isUnit.map red).ne_zero
      dsimp only [w]
      rw [xp, one_mul, map_mul, mul_div_cancel_right₀ _ nz]
    rw [show residue R (x t) = red (x t) from rfl, v, ← ha, ← hb, ← map_div₀]
    exact isAlgebraic_algebraMap _
  have rel : ∑ t, algebraMap ℂ (ResidueField R) (c t) * red (w t) = 0 := by
    simpa only [map_sum, map_mul, AlgHom.commutes, map_zero] using congrArg red wrel
  have zero₀ : red (w (r 0)) = 0 := (residue_eq_zero_iff _).mpr ((wsupport _).mpr (Or.inl rfl))
  have zero₁ : red (w (r 1)) = 0 := (residue_eq_zero_iff _).mpr ((wsupport _).mpr (Or.inr rfl))
  have pivot : red (w (r 4)) = 1 := by rw [wp, map_one]
  have param := (cubicCommonLineResidue r c live (red ∘ w) zero₀ zero₁ pivot rel tr).1
  have Lunit : IsUnit (algebraMap ℂ R A * x (r 2) + algebraMap ℂ R B * x (r 3)) := by
    apply notMem_maximalIdeal.mp
    intro h
    have nonzero := cubicCommonLineResidualFactor r c live (red ∘ w) zero₀ zero₁ pivot rel param A B bnz
    have eq := congrArg red (show
      algebraMap ℂ R A * w (r 2) + algebraMap ℂ R B * w (r 3) =
        (algebraMap ℂ R A * x (r 2) + algebraMap ℂ R B * x (r 3)) * (↑u⁻¹ : R) from by
          dsimp only [w]
          ring)
    simp only [map_add, map_mul, AlgHom.commutes] at eq
    apply nonzero
    change algebraMap ℂ (ResidueField R) A * red (w (r 2)) +
      algebraMap ℂ (ResidueField R) B * red (w (r 3)) = 0
    rw [eq]
    have hz := (residue_eq_zero_iff _).mpr h
    simp only [map_add, map_mul] at hz
    exact mul_eq_zero_of_left hz _
  let J : Ideal R := Ideal.span {x (r 0)}
  have inSpan : x (r 1) ∈ J := (J.mul_unit_mem_iff_mem ((notMem_maximalIdeal.mp live₄).mul Lunit)).mp
    (by simpa only [← mul_assoc] using factor)
  have principal : J = m := by
    rw [show m = _ from parameters]
    exact le_antisymm (Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp)))
      (Ideal.span_le.mpr (Set.insert_subset (Ideal.mem_span_singleton_self _)
        (Set.singleton_subset_iff.mpr inSpan)))
  let C : CubicCommonLineChart D r := {
    R := R
    left := w
    ratios := wvalues
    pivot := wp
    support := wsupport
    uniformizer := (Ideal.span_singleton_mul_right_unit u⁻¹.isUnit (x (r 0))).trans principal
    parameter := param
  }
  obtain ⟨q, y, yq, yvalues⟩ := cubicCommonLineRightRatios D C
  obtain ⟨z, hz, _⟩ := cubicCommonTimeRatioAtSixOnLine D full mixed six e known i j k before C q y yq yvalues
  exact ⟨z, hz⟩

end
end SquareFreeQuintic
