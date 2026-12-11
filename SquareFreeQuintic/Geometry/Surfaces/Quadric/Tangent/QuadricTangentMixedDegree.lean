/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentTimeBounds
import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import Mathlib.Tactic

/-! The right linear system of the actual remaining tangent pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter MvPolynomial
open scoped Topology
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

/-- On the actual Segre chart, the original right coordinates are the
reduced cofactors, with a common nonzero projective scale. -/
theorem quadricTangentSmallPencilCofactors {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {c : Fin 5 → ℂ} {h : ℕ} (m : QuadricTangentSmallPencil D c h) (live : ∀ i,c i≠0)
    (full : fullProjections D 2) :
    let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame m.numbering) c m.chart
    ∃ (b : Fin 5 → A) (t : K), t≠0 ∧
      (∀ i, m.numerator-C (D.θ i)*m.denominator=(a i)^2*b i) ∧
      (∀ i, aeval m.point (b i)=t*D.b i) ∧ (∀ i j,(b i).degreeOf j≤4) := by
  intro a
  obtain ⟨η,r,δ,ηn,rn,sq,coordinates⟩ := m.normalizedChart
  obtain ⟨t,b,tn,root,value⟩ := quadricAffineReducedCofactors D full.2.2.2 m.point m.independent m.scale
    m.scaleLive a m.original m.numerator m.denominator m.denominatorLive m.time m.rootSquares
  have exactDegree (i : Fin 5) (j : Fin 2) : (a i).degreeOf j=1 :=
    quadricTangentCoordinateAxisDegree m.numbering c live m.chart η r δ ηn rn sq coordinates i j
  refine ⟨b,t,tn,root,value,fun i j => ?_⟩
  have an : a i≠0 := by
    intro zero
    have eq := congrArg (degreeOf j) zero
    rw [exactDegree,degreeOf_zero] at eq
    exact one_ne_zero eq
  by_cases bn : b i=0
  · simp [bn]
  have cap := (degreeOf_sub_le j m.numerator (C (D.θ i)*m.denominator)).trans
    (max_le_max le_rfl (degreeOf_C_mul_le m.denominator j _))
  rw [root i,degreeOf_mul_eq (pow_ne_zero 2 an) bn,degreeOf_pow_eq _ _ _ an,exactDegree,
    m.axisDegree,m.degreeSix] at cap
  omega

private theorem quadricBoxHilbertUpper (a b : Fin 5 → A) (h : ℕ)
    (ha : ∀ i j, (a i).degreeOf j ≤ 1) (hb : ∀ i j, (b i).degreeOf j ≤ h) (n s : ℕ) :
    biHilbert a b n s ≤ (n+h*s+1)^2 := by
  have incl : Submodule.span ℂ (biMonomialValues a b n s) ≤ quadricAffineBox (n+h*s) (n+h*s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨I,J,hI,hJ,rfl⟩
    have bound (j : Fin 2) : (∏ i,a i ^ I i * b i ^ J i).degreeOf j≤n+h*s := by
      calc
        _ ≤ ∑ i,(a i ^ I i * b i ^ J i).degreeOf j := degreeOf_prod_le j _ _
        _ ≤ ∑ i,(I i+h*J i) := by
          apply sum_le_sum
          intro i _
          have left := (degreeOf_pow_le j (a i) (I i)).trans (Nat.mul_le_mul_left (I i) (ha i j))
          have right := (degreeOf_pow_le j (b i) (J i)).trans (Nat.mul_le_mul_left (J i) (hb i j))
          exact (degreeOf_mul_le ..).trans (by simpa only [mul_one,Nat.mul_comm (J i) h] using add_le_add left right)
        _ = _ := by rw [sum_add_distrib,← mul_sum,hI,hJ]
    exact (quadricAffineBoxMem _ _ _).mpr ⟨bound 0,bound 1⟩
  have rank := Submodule.finrank_mono incl
  rw [quadricAffineBoxRank,← pow_two] at rank
  exact rank

/-- The actual degree-six tangent pencil determines `HJ=8`. The upper
bound uses the original cofactor system of separate degrees at most four. -/
theorem quadricTangentSmallPencilMixedDegree {K : Type} [Field K] [Algebra ℂ K] {D : Branch K}
    {c : Fin 5 → ℂ} {d : ℕ → ℕ} (m : QuadricTangentSmallPencil D c (d 1)) (live : ∀ i,c i≠0)
    (full : fullProjections D 2) (mixed : MixedDegrees D 2 d) (left : d 0=2) : d 1=8 := by
  let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame m.numbering) c m.chart
  obtain ⟨b,t,tn,_,value,bd⟩ := quadricTangentSmallPencilCofactors m live full
  obtain ⟨η,r,δ,ηn,rn,sq,coordinates⟩ := m.normalizedChart
  have ad (i j) : (a i).degreeOf j≤1 :=
    (quadricTangentCoordinateAxisDegree m.numbering c live m.chart η r δ ηn rn sq coordinates i j).le
  have estimate (k : ℕ) : biHilbert D.a D.b (17*k) (1*k) ≤ (21*k+1)^2 := by
    have bound := quadricBoxHilbertUpper a b 4 ad bd (17*k) (1*k)
    rw [biHilbertScaledImage (aeval m.point) m.independent a b D.a D.b m.scale t m.scaleLive tn m.original value,
      show 17*k+4*(1*k)+1=21*k+1 by ring] at bound
    exact bound
  have upper : Tendsto (fun k : ℕ => 2*(((21*k+1)^2:ℕ):ℝ)/(k:ℝ)^2) atTop (𝓝 882) := by
    apply (quadraticLimit 882 84 2).congr
    intro k
    push_cast
    ring
  have comparison := le_of_tendsto_of_tendsto (mixed 17 1 (by decide) (by decide)) upper
    (Eventually.of_forall fun k => by
      have le : (biHilbert D.a D.b (17*k) (1*k):ℝ) ≤ (((21*k+1)^2:ℕ):ℝ) := by exact_mod_cast estimate k
      change 2*(biHilbert D.a D.b (17*k) (1*k):ℝ)/(k:ℝ)^2 ≤ 2*(((21*k+1)^2:ℕ):ℝ)/(k:ℝ)^2
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (sq_nonneg _))
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,left] at comparison
  have min : 8≤d 1 := by have h := m.mixedLower; rw [m.degreeSix] at h; omega
  by_contra hn
  have h : (9:ℝ) ≤ d 1 := by exact_mod_cast (show 9≤d 1 by omega)
  have nonneg : (0:ℝ) ≤ d 2 := by positivity
  linarith only [comparison,h,nonneg]

end
end SquareFreeQuintic
