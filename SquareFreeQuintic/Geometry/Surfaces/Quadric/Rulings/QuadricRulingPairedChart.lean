/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingLocalRing
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLinePaired
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
import Mathlib.Tactic

/-! The two blocks of the original paired surface over the generic point of a ruling. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial IsLocalRing
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

def quadricSplitLeftForm (points : Fin 2 → Fin 5 → ℂ) (k : Fin 5 → ℂ) (i : Fin 5) : A :=
  C (k i)*(X 0-C (points 0 i))*(X 1-C (points 1 i))

/-- The original paired ratios in the DVR of a ruling line. -/
structure QuadricPairedRulingChart {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (p : Fin 2 → K) (varied fixed : Fin 2) (a : ℂ) (i : Fin 5) where
  localRing : QuadricRulingLocalRing p varied fixed a
  leftPivot : Fin 5
  rightPivot : Fin 5
  param : Fin 5
  left : Fin 5 → localRing.R
  right : Fin 5 → localRing.R
  leftValue : ∀ j, algebraMap localRing.R K (left j) = D.a j/D.a leftPivot
  rightValue : ∀ j, algebraMap localRing.R K (right j) = D.b j/D.b rightPivot
  leftOne : left leftPivot = 1
  rightOne : right rightPivot = 1
  normal : Associated (localRing.evaluate (X fixed - C a)) (left i)
  leftOff : ∀ j, j ≠ i → IsUnit (left j)
  transcendental : Transcendental ℂ (residue localRing.R (left param))

set_option maxHeartbeats 1400000 in
/-- The original left ratios are regular on the line chart, only the cut
coordinate vanishes, and the right ratios use a pivot of maximal norm. -/
theorem quadricPairedRulingChart {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p)
    (gen : IntermediateField.adjoin ℂ (Set.range p) = ⊤)
    (s : K) (snz : s ≠ 0) (points : Fin 2 → Fin 5 → ℂ)
    (separate : ∀ a, Function.Injective (points a)) (k : Fin 5 → ℂ) (knz : ∀ i,k i ≠ 0)
    (actual : ∀ i, aeval p (quadricSplitLeftForm points k i) = s*D.a i)
    (varied fixed : Fin 2) (apart : fixed ≠ varied) (i : Fin 5) :
    Nonempty (QuadricPairedRulingChart D p varied fixed (points fixed i) i) := by
  let a := points fixed i
  obtain ⟨B⟩ := quadricRulingLocalRing p ind gen varied fixed apart a
  let R := B.R
  let t := B.evaluate
  let A₀ := quadricSplitLeftForm points k
  let φ := quadricPencilRestrict varied a
  have factor (j : Fin 5) : A₀ j = C (k j)*(X varied - C (points varied j))*(X fixed - C (points fixed j)) := by
    fin_cases varied <;> fin_cases fixed <;> simp_all [A₀,quadricSplitLeftForm]; ring
  have restrict (j : Fin 5) : φ (A₀ j) = Polynomial.C (k j)*(Polynomial.X-Polynomial.C (points varied j))*
      Polynomial.C (a-points fixed j) := by
    simp [factor,φ,quadricPencilRestrict,apart,Polynomial.C_sub]
  have live (j : Fin 5) (off : j ≠ i) : IsUnit (t (A₀ j)) := by
    apply notMem_maximalIdeal.mp
    intro mem
    have q := (B.atLine _).mp mem
    change φ (A₀ j) = 0 at q
    rw [restrict] at q
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (knz j)) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ((separate fixed).ne off.symm))) q
  let o := i+1
  have away : o ≠ i := by simp [o]
  let w : Rˣ := (live o away).unit
  have wValue : (w:R) = t (A₀ o) := (live o away).unit_spec
  let x (j : Fin 5) : R := t (A₀ j)*(↑w⁻¹:R)
  have timesPivot (j : Fin 5) : x j*t (A₀ o) = t (A₀ j) := by
    rw [← wValue]
    exact w.inv_mul_cancel_right _
  have xOne : x o = 1 := by
    change t (A₀ o)*(↑w⁻¹:R)=1
    rw [← wValue,Units.mul_inv]
  have left (j : Fin 5) : algebraMap R K (x j) = D.a j/D.a o := by
    apply (eq_div_iff (D.unitCoords _).1).mpr
    have eq := congrArg (algebraMap R K) (timesPivot j)
    have value (j : Fin 5) : algebraMap R K (t (A₀ j)) = s*D.a j := (B.value _).trans (actual j)
    rw [map_mul,value,value,mul_left_comm (algebraMap R K (x j)) s] at eq
    exact mul_left_cancel₀ snz eq
  have norm : Associated (t (X fixed - C a)) (x i) := by
    let b := t (X varied - C (points varied i))
    have unitB : IsUnit b := by
      apply notMem_maximalIdeal.mp
      intro mem
      have h := (B.atLine _).mp mem
      have nonzero : φ (X varied - C (points varied i)) ≠ 0 := by
        simpa [φ,quadricPencilRestrict] using Polynomial.X_sub_C_ne_zero (points varied i)
      exact nonzero h
    have unitK : IsUnit (t (C (k i))) := (IsUnit.mk0 _ (knz i)).map (t.toRingHom.comp C)
    have eq : x i = t (X fixed - C a)*(t (C (k i))*b*(↑w⁻¹:R)) := by
      change t (A₀ i)*(↑w⁻¹:R) = _
      rw [factor,map_mul,map_mul]
      dsimp only [a,b]
      ring
    rw [eq]
    exact associated_mul_unit_right _ _ ((unitK.mul unitB).mul (w⁻¹).isUnit)
  let j := i+2
  have ji : j ≠ i := (show ∀ t : Fin 5, t+2 ≠ t by decide) i
  have jo : j ≠ o := (show ∀ t : Fin 5, t+2 ≠ t+1 by decide) i
  let red : R →ₐ[ℂ] ResidueField R := IsScalarTower.toAlgHom ℂ R _
  have tr : Transcendental ℂ (residue R (x j)) := by
    intro algebraic
    obtain ⟨b,hb⟩ := algebraicComplexScalar algebraic
    have equal : red (t (A₀ j)) = algebraMap ℂ (ResidueField R) b * red (t (A₀ o)) := by
      have values := congrArg red (timesPivot j)
      rw [map_mul,show red (x j) = algebraMap ℂ (ResidueField R) b from hb.symm] at values
      exact values.symm
    have dead : t (A₀ j - C b*A₀ o) ∈ maximalIdeal R := by
      apply (residue_eq_zero_iff _).mp
      change red (t (A₀ j - C b*A₀ o)) = 0
      simp only [map_sub,map_mul,show red (t (C b)) = algebraMap ℂ (ResidueField R) b from
        (red.comp t).commutes b,equal,sub_self]
    have obs := (B.atLine _).mp dead
    change φ (A₀ j - C b*A₀ o) = 0 at obs
    rw [map_sub,map_mul,restrict,restrict] at obs
    have atPivot := congrArg (Polynomial.eval (points varied o)) obs
    have bad : k j*(points varied o-points varied j)*(a-points fixed j)=0 := by
      simpa using atPivot
    exact (mul_ne_zero (mul_ne_zero (knz j) (sub_ne_zero.mpr ((separate varied).ne jo.symm)))
      (sub_ne_zero.mpr ((separate fixed).ne ji.symm))) bad
  obtain ⟨q,y,yOne,right⟩ := cubicRightRatiosInDvr D R
  exact ⟨⟨B,o,q,j,x,y,left,right,xOne,yOne,norm,fun j hj => (live j hj).mul (w⁻¹).isUnit,tr⟩⟩

end
end SquareFreeQuintic
