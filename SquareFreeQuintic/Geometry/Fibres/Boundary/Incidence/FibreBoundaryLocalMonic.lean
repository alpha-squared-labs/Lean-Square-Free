/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryMonicPowers
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySupportCentre
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryParameterSums

/-! One local support coordinate in the full incidence parameter ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial IsLocalRing
noncomputable section

/-- The local chart after adding the vanishing opposite coordinate. -/
abbrev fibreBoundarySupportLocalRing (R : Type) [CommRing R] [IsLocalRing R] :=
  Localization.AtPrime (fibreBoundarySupportCentre R)

/-- The old parameters and the monic support equation, at their specified centre. -/
def fibreBoundarySupportStepIdeal {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (a : R) (h : ℕ) : Ideal (fibreBoundarySupportLocalRing R) :=
  (I.map (C : R →+* R[X]) ⊔ Ideal.span {X^h-C a}).map (algebraMap R[X] _)

/-- Adding one supported coordinate preserves the inclusion of the maximal
ideal in the radical. Every local parameter quotient has the indicated
exact length, also when the centre is singular. -/
theorem fibreBoundaryLocalMonicPowers {R : Type} [CommRing R] [IsLocalRing R]
    (I : Ideal R) (primary : maximalIdeal R ≤ I.radical)
    (a : R) (ha : a ∈ maximalIdeal R) (h : ℕ) (pos : 0<h) :
    let S := fibreBoundarySupportLocalRing R
    let K := fibreBoundarySupportStepIdeal I a h
    maximalIdeal S ≤ K.radical ∧ ∀ n : ℕ,
      Module.length S (S ⧸ K^n) = h * ∑ k : Fin n, Module.length R (R ⧸ (I)^(n-k.val)) := by
  intro S K
  let J := I.map (C : R →+* R[X]) ⊔ Ideal.span {X^h-C a}
  let P := fibreBoundarySupportCentre R
  have constants : (maximalIdeal R).map (C : R →+* R[X]) ≤ J.radical :=
    ((Ideal.map_mono primary).trans (Ideal.map_radical_le ..)).trans (Ideal.radical_mono le_sup_left)
  have x : X ∈ J.radical := by
    apply Ideal.mem_radical_of_pow_mem (m := h)
    have ca : C a ∈ J.radical := constants (Ideal.mem_map_of_mem _ ha)
    have rel : X^h-C a ∈ J := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    exact sub_add_cancel (X^h) (C a) ▸ J.radical.add_mem (Ideal.le_radical rel) ca
  have support : P ≤ J.radical := by
    intro f hf
    have inside : f.coeff 0 ∈ maximalIdeal R := (residue_eq_zero_iff _).mp hf
    have coeff (k : ℕ) : f.coeff k ∈ (maximalIdeal R)^(1-k) := by cases k <;> simp [inside]
    have included := (fibreBoundaryVariableParameterPowers (maximalIdeal R) 1 f).mpr coeff
    rw [pow_one] at included
    exact (sup_le constants (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr x))) included
  refine ⟨?_,fun n => ?_⟩
  · rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P S]
    exact (Ideal.map_mono support).trans (Ideal.map_radical_le ..)
  · have nil : IsNilpotent (Ideal.Quotient.mk (J^n) X) := by
      obtain ⟨b,hb⟩ := (Ideal.mem_radical_iff.mp x)
      refine ⟨b*n,?_⟩
      rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,pow_mul]
      exact Ideal.pow_mem_pow hb n
    change Module.length S (S ⧸ (J.map (algebraMap R[X] S))^n) = _
    rw [←Ideal.map_pow]
    exact (fibreBoundarySupportCentreLength (J^n) nil).trans (fibreBoundaryMonicParameterLength I a h pos n)

open Filter
open scoped Topology

/-- The factorial-normalized leading coefficient of powers of a specified
parameter ideal on the local boundary chart. -/
def fibreBoundaryParameterWeight {R : Type} [CommRing R] (I : Ideal R) (r μ : ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((Module.length R (R ⧸ (I)^n)).toNat : ℝ)/(n:ℝ)^r)
    atTop (𝓝 ((μ:ℝ)/r.factorial))

/-- With the factorial normalization, the full parameter multiplicity is
multiplied by the degree of the new monic support equation. -/
theorem fibreBoundaryLocalMonicWeight {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (primary : maximalIdeal R ≤ I.radical) (a : R) (ha : a ∈ maximalIdeal R)
    (h : ℕ) (pos : 0<h) (r μ : ℕ) (dim : r=1 ∨ r=2) (old : fibreBoundaryParameterWeight I r μ) :
    fibreBoundaryParameterWeight (fibreBoundarySupportStepIdeal I a h) (r+1) (h*μ) := by
  let S := fibreBoundarySupportLocalRing R
  let K := fibreBoundarySupportStepIdeal I a h
  let x (n : ℕ) : ℝ := (Module.length R (R ⧸ (I)^n)).toNat
  have powers := (fibreBoundaryLocalMonicPowers I primary a ha h pos).2
  have values (n : ℕ) : ((Module.length S (S ⧸ K^n)).toNat : ℝ) = h * ∑ k : Fin n, x (n-k.val) := by
    rw [powers,ENat.toNat_mul,ENat.toNat_natCast,ENat.toNat_sum fun _ _ => fibreBoundaryParameterPowersFinite I primary _]
    push_cast
    rfl
  have sum := fibreBoundaryParameterSumLimit x r dim ((μ:ℝ)/r.factorial) old
  have scale : (h:ℝ)*((μ:ℝ)/r.factorial/((r+1:ℕ):ℝ)) = ((h*μ:ℕ):ℝ)/(r+1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  unfold fibreBoundaryParameterWeight
  rw [←scale]
  apply (sum.const_mul (h:ℝ)).congr fun n => ?_
  change _ = ((Module.length S (S ⧸ K^n)).toNat : ℝ)/_
  rw [values,mul_div_assoc]

end
end SquareFreeQuintic
