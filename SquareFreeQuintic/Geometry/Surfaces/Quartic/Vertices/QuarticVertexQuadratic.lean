/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreNormalParameters
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic

/-! The ternary incidence equation in a regular two-parameter chart. -/

@[expose] public section
namespace SquareFreeQuintic
open IsLocalRing

private theorem coefficientOfSquare {R : Type} [CommRing R] (x y A B C : R)
    (regular : IsSMulRegular (R ⧸ Ideal.span {x}) y)
    (relation : A*x^2+B*x*y+C*y^2 = 0) : C ∈ Ideal.span {x} := by
  let q := Ideal.Quotient.mk (Ideal.span ({x} : Set R))
  have qx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
  have hc : q C * q y^2 = 0 := by
    simpa only [map_add,map_mul,map_pow,map_zero,qx,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] using
      congrArg q relation
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (regular.pow 2).right_eq_zero_of_smul
  change q (y^2) * q C = 0
  rw [map_pow,mul_comm]
  exact hc

/-- At a normal surface point, a vanishing ternary sum of squares with
unit coefficients prevents any two of its three entries from generating
the maximal ideal. The proof uses regularity of the two parameters and
works directly with the incidence equation in the original local ring. -/
theorem quarticVertexPairCannotGenerate {R : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (dim : ringKrullDim R = 2) (two : IsUnit (2 : R)) {x y z a b c : R}
    (nx : x ≠ 0) (ny : y ≠ 0) (hz : z ∈ maximalIdeal R)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (relation : a*x^2+b*y^2+c*z^2 = 0) :
    Ideal.span {x,y} ≠ maximalIdeal R := by
  intro generated
  let m := maximalIdeal R
  have hx : x ∈ m := by
    change x ∈ maximalIdeal R
    rw [←generated]
    exact Ideal.subset_span (by simp)
  have hy : y ∈ m := by
    change y ∈ maximalIdeal R
    rw [←generated]
    exact Ideal.subset_span (by simp)
  have height (P : Ideal R) (hp : P.IsPrime) (px : x ∈ P) (py : y ∈ P) : 2 ≤ P.height := by
    have includes : m ≤ P := by
      rw [show m = Ideal.span {x,y} from generated.symm]
      exact Ideal.span_le.mpr fun z hz => (Set.mem_insert_iff.mp hz).elim
        (fun e => e.symm ▸ px) (fun h => (Set.mem_singleton_iff.mp h).symm ▸ py)
    have eq : P = m := (maximalIdeal.isMaximal R).eq_of_le hp.ne_top includes |>.symm
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [dim] at h
    simpa only [eq] using (WithBot.coe_le_coe.mp h.ge : (2 : ℕ∞) ≤ m.height)
  have regY := (fibreCentreNormalParameterRegular x y nx height).2
  have regX := (fibreCentreNormalParameterRegular y x ny (fun P h a b => height P h b a)).2
  obtain ⟨s,t,rep⟩ := Ideal.mem_span_pair.mp (generated.symm ▸ hz)
  let A := a+c*s^2
  let B := 2*c*s*t
  let C := b+c*t^2
  have eq : A*x^2+B*x*y+C*y^2 = 0 := by
    dsimp only [A,B,C]
    rw [←rep] at relation
    linear_combination relation
  have rev : C*y^2+B*y*x+A*x^2 = 0 := by linear_combination eq
  have hA := coefficientOfSquare y x C B A regX rev
  have hC := coefficientOfSquare x y A B C regY eq
  obtain ⟨a',ea⟩ := Ideal.mem_span_singleton'.mp hA
  obtain ⟨c',ec⟩ := Ideal.mem_span_singleton'.mp hC
  have hB : B ∈ m := by
    have factor : (x*y)*(a'*x+B+c'*y) = 0 := by
      rw [←ea,←ec] at eq
      linear_combination eq
    have zero := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero nx ny)
    have sum : a'*x+c'*y ∈ m := m.add_mem (m.mul_mem_left _ hx) (m.mul_mem_left _ hy)
    have e : B = -(a'*x+c'*y) := by linear_combination zero
    exact e.symm ▸ m.neg_mem sum
  have sUnit : IsUnit s := by
    by_contra hs
    have inA : A ∈ m := ((Ideal.span_singleton_le_iff_mem m).mpr hy) hA
    apply (show ¬ IsUnit a from ?_) ha
    change a ∈ m
    have s₂ : s^2 ∈ m := by simpa only [pow_two] using m.mul_mem_left s (show s ∈ m from hs)
    simpa only [A,add_sub_cancel_right] using m.sub_mem inA (m.mul_mem_left c s₂)
  have tUnit : IsUnit t := by
    by_contra ht
    have inC : C ∈ m := ((Ideal.span_singleton_le_iff_mem m).mpr hx) hC
    apply (show ¬ IsUnit b from ?_) hb
    change b ∈ m
    have t₂ : t^2 ∈ m := by simpa only [pow_two] using m.mul_mem_left t (show t ∈ m from ht)
    simpa only [C,add_sub_cancel_right] using m.sub_mem inC (m.mul_mem_left c t₂)
  exact hB (((two.mul hc).mul sUnit).mul tUnit)

end SquareFreeQuintic
