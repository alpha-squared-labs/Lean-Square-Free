/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSchubertBoundary
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreBracketSaturation
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Removing the Schubert boundary factor in the homogeneous bracket ring. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ
local notation "M" => MvPolynomial (Fin 5 × Fin 2) ℂ

private theorem zeroCriterion (P : Pl) : fibreCentreBracketMap P=0 ↔
    P∈fibreCentreIncidenceIdeal (⊥ : Ideal A₅) := by
  rw [fibreCentreIncidenceIdealIff]
  constructor
  · intro eqn y _ u
    let z (ij : Fin 5 × Fin 2) : ℂ := ![y ij.1,u ij.1] ij.2
    change aeval (fibreCentreMinors (fun i => z (i,0)) (fun i => z (i,1))) P=0
    rw [←fibreCentreBracketAt,eqn,map_zero]
  · intro van
    apply MvPolynomial.funext
    intro z
    rw [map_zero,←aeval_eq_eval,fibreCentreBracketAt,aeval_eq_eval]
    exact van _ (by intro F hF; rw [Ideal.mem_bot.mp hF,map_zero]) _

/-- Equality of two expressions in the bracket algebra is preserved by
taking their components of any specified Plücker degree. -/
theorem fibreCentreBracketComponent {P Q : Pl} (eqn : fibreCentreBracketMap P=fibreCentreBracketMap Q) (n : ℕ) :
    fibreCentreBracketMap (homogeneousComponent n P)=fibreCentreBracketMap (homogeneousComponent n Q) := by
  have mem := (zeroCriterion (P-Q)).mp (by rw [map_sub,eqn,sub_self])
  have co := (zeroCriterion _).mpr (fibreCentreIncidenceIdealHomogeneous _ _ mem n)
  simpa only [map_sub,sub_eq_zero] using co

/-- Every nonzero chart polynomial has a homogeneous lift with no Schubert
boundary factor. Each division lowers the Plücker degree by one. -/
theorem fibreCentrePrimitiveChartLift (q : A₆) (nz : q≠0) :
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ fibreCentreAffinePluckerMap H=q ∧ H∉fibreCentrePivotBoundary := by
  obtain ⟨F,hom,eqn⟩ := fibreCentreHomogeneousChartLift q
  suffices lower : ∀ (n : ℕ) (P : Pl), P.IsHomogeneous n → fibreCentreAffinePluckerMap P=q →
      ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ fibreCentreAffinePluckerMap H=q ∧ H∉fibreCentrePivotBoundary by
    exact lower _ F hom eqn
  intro n
  induction n with
  | zero =>
    intro P hP chart
    refine ⟨P,0,hP,chart,?_⟩
    intro bad
    obtain ⟨B,fac⟩ := (fibreCentrePivotBoundaryIff P).mp bad
    rw [mul_comm] at fac
    have eqn := fibreCentreBracketComponent fac 0
    have pivot : fibreCentrePivot.IsHomogeneous 1 := isHomogeneous_X .. 
    rw [homogeneousComponent_eq_self hP,pivot.homogeneousComponent_mul_right] at eqn
    exact nz (chart.symm.trans ((fibreCentreChartOfBracketEq eqn).trans (map_zero _)))
  | succ n ih =>
    intro P hP chart
    by_cases bad : P∈fibreCentrePivotBoundary
    · obtain ⟨B,fac⟩ := (fibreCentrePivotBoundaryIff P).mp bad
      rw [mul_comm] at fac
      have eqn := fibreCentreBracketComponent fac (n+1)
      have pivot : fibreCentrePivot.IsHomogeneous 1 := isHomogeneous_X ..
      rw [homogeneousComponent_eq_self hP,pivot.homogeneousComponent_mul_right,ite_eq_left (by omega),
        Nat.add_sub_cancel] at eqn
      apply ih (homogeneousComponent n B) (homogeneousComponent_isHomogeneous n B)
      have same := fibreCentreChartOfBracketEq eqn
      rwa [map_mul,fibreCentreChartPivot,mul_one,chart,eq_comm] at same
    · exact ⟨P,_,hP,chart,bad⟩

/-- A homogeneous lift without a pivot factor already generates its saturated
principal ideal in the bracket algebra. -/
theorem fibreCentreCancelPivotPowers (H : Pl) (primitive : H∉fibreCentrePivotBoundary)
    (P : Pl) (k : ℕ) (B : Pl) (eqn : fibreCentreBracketMap (fibreCentrePivot^k*P)=fibreCentreBracketMap (H*B)) :
    ∃ Q : Pl, fibreCentreBracketMap P=fibreCentreBracketMap (H*Q) := by
  induction k generalizing B with
  | zero => exact ⟨B,by simpa only [pow_zero,one_mul] using eqn⟩
  | succ k ih =>
    have eqfac : fibreCentreBracketMap (H*B)=fibreCentreBracketMap (fibreCentrePivot*(fibreCentrePivot^k*P)) := by
      simpa only [pow_succ',mul_assoc] using eqn.symm
    have mem := (fibreCentrePivotBoundaryIff (H*B)).mpr ⟨_,eqfac⟩
    have bmem := (fibreCentrePivotBoundaryPrime.mem_or_mem mem).resolve_left primitive
    obtain ⟨C,hC⟩ := (fibreCentrePivotBoundaryIff B).mp bmem
    apply ih C
    apply mul_left_cancel₀ fibreCentreBracketPivotNe
    calc
      _ = fibreCentreBracketMap (fibreCentrePivot*(fibreCentrePivot^k*P)) := (map_mul ..).symm
      _ = fibreCentreBracketMap (H*B) := eqfac.symm
      _ = _ := by simp only [map_mul,hC]; ring

end
end SquareFreeQuintic
