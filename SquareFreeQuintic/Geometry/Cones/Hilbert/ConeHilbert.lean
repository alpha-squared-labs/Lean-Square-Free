/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The Hilbert series coefficient calculation. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial Finset
open scoped Topology
noncomputable section

/-- Free bidegree piece with two blocks of h+1 variables, shifted by (x,y). -/
def coneBoxCount (h a b x y : ℕ) : ℝ :=
  if x ≤ a ∧ y ≤ b then ((a-x+h).choose h : ℝ) * (b-y+h).choose h else 0

/-- Coefficient of a series after multiplying by one factor (1−zᵘwᵛ) per cut. -/
def coneCutDifference {R : Type*} [Sub R] (f : ℕ → ℕ → R) :
    List (ℕ × ℕ) → ℕ → ℕ → R
  | [], x, y => f x y
  | (u,v)::cuts, x, y => coneCutDifference f cuts x y - coneCutDifference f cuts (x+u) (y+v)

private def shiftedConeBox (h : ℕ) (a b : ℝ) (x y : ℕ) : ℝ[X] :=
  ∏ j ∈ range h, ((C a + C ((j:ℝ)+1-x)*X)*(C b + C ((j:ℝ)+1-y)*X))

private theorem normalizedConeLimit (p : ℝ[X]) (d : ℕ) (h : ∀ i < d, p.coeff i = 0) :
    Tendsto (fun k : ℕ => (k:ℝ)^d*p.eval (k:ℝ)⁻¹) atTop (𝓝 (p.coeff d)) := by
  obtain ⟨q,rfl⟩ := X_pow_dvd_iff.mpr h
  have inv : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [show ((X:ℝ[X])^d*q).coeff d = q.eval 0 by rw [mul_comm,coeff_mul_X_pow',ite_eq_left le_rfl]; simp [← coeff_zero_eq_eval_zero]]
  apply (q.continuous.continuousAt.tendsto.comp inv).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  simp only [Function.comp_apply,eval_mul,eval_pow,eval_X,inv_pow]
  field_simp

private theorem prodCoeff1 (p q : ℝ[X]) : (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]

private theorem prodCoeff2 (p q : ℝ[X]) : (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]

private theorem prodCoeff3 (p q : ℝ[X]) : (p*q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 + p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]


private theorem oneBoxScale (h k A x : ℕ) (hk : k ≠ 0) (hx : x ≤ k*A) :
    (k:ℝ)^h * (∏ j ∈ range h, ((A:ℝ)+((j:ℝ)+1-x)*(k:ℝ)⁻¹)) =
      (h.factorial:ℝ) * ((k*A-x+h).choose h : ℝ) := by
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod,show (k:ℝ)^h = ∏ _ ∈ range h, (k:ℝ) by simp]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  push_cast [Nat.cast_sub hx]
  field_simp
  ring

private theorem coneCutScale (h A B : ℕ) (ha : 0 < A) (hb : 0 < B) (cuts : List (ℕ × ℕ)) (x y : ℕ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^(2*h) *
      (coneCutDifference (shiftedConeBox h A B) cuts x y).eval (k:ℝ)⁻¹ =
      (h.factorial:ℝ)^2 * coneCutDifference (coneBoxCount h (k*A) (k*B)) cuts x y := by
  induction cuts generalizing x y with
  | nil =>
    filter_upwards [eventually_ge_atTop (max x y + 1)] with k hk
    have kp : k ≠ 0 := by omega
    have hx : x ≤ k*A := (show x ≤ k by omega).trans (Nat.le_mul_of_pos_right _ ha)
    have hy : y ≤ k*B := (show y ≤ k by omega).trans (Nat.le_mul_of_pos_right _ hb)
    simp only [coneCutDifference,shiftedConeBox,eval_prod,eval_mul,eval_add,eval_C,eval_X,
      prod_mul_distrib,coneBoxCount,hx,hy,true_and,ite_true,two_mul,pow_add]
    linear_combination
      (oneBoxScale h k A x kp hx) * ((k:ℝ)^h * ∏ j ∈ range h, ((B:ℝ)+((j:ℝ)+1-y)*(k:ℝ)⁻¹)) +
      ((h.factorial:ℝ)*((k*A-x+h).choose h : ℝ)) * (oneBoxScale h k B y kp hy)
  | cons uv cuts ih =>
    obtain ⟨u,v⟩ := uv
    filter_upwards [ih x y,ih (x+u) (y+v)] with k a b
    simp only [coneCutDifference,eval_sub,mul_sub,a,b]

private theorem coneCutLeadingLimit (h r A B : ℕ) (ha : 0 < A) (hb : 0 < B) (hr : r ≤ 2*h)
    (cuts : List (ℕ × ℕ)) (V : ℝ)
    (zeros : ∀ i < 2*h-r, (coneCutDifference (shiftedConeBox h A B) cuts 0 0).coeff i = 0)
    (lead : (r.factorial:ℝ) * (coneCutDifference (shiftedConeBox h A B) cuts 0 0).coeff (2*h-r) =
      (h.factorial:ℝ)^2 * V) :
    Tendsto (fun k : ℕ => (r.factorial:ℝ)*coneCutDifference (coneBoxCount h (k*A) (k*B)) cuts 0 0/(k:ℝ)^r)
      atTop (𝓝 V) := by
  let p := coneCutDifference (shiftedConeBox h A B) cuts 0 0
  let c : ℝ := r.factorial/(h.factorial:ℝ)^2
  have hp : (h.factorial:ℝ) ≠ 0 := by positivity
  have hlim := (normalizedConeLimit p (2*h-r) zeros).const_mul c
  have vol : c*p.coeff (2*h-r) = V := by
    change _ / _ * _ = _
    field_simp
    simpa [mul_comm] using lead
  rw [vol] at hlim
  apply hlim.congr'
  filter_upwards [coneCutScale h A B ha hb cuts 0 0,eventually_gt_atTop (0:ℕ)] with k scale hk
  have kp : (k:ℝ) ≠ 0 := by positivity
  change _/_ * ((k:ℝ)^(2*h-r)*p.eval (k:ℝ)⁻¹) = _/_
  have powK : (k:ℝ)^(2*h-r)*(k:ℝ)^r = (k:ℝ)^(2*h) := by rw [← pow_add,Nat.sub_add_cancel hr]
  field_simp
  simp only [one_div]
  change _*p.eval (k:ℝ)⁻¹ = _ at scale
  linear_combination p.eval (k:ℝ)⁻¹ * powK + scale

def ambientVolume (A B : ℝ) : ℝ := 5*A^4*B + 60*A^3*B^2 + 120*A^2*B^3 + 40*A*B^4

/-- Homogeneous version of the volume of a paired image. -/
def pairedVolume (r l s : ℕ) (A B : ℝ) : ℝ :=
  if r = 2 then l*(2*B^2+2*A*B) + s*(A^2+4*A*B)
  else l*(4*B^3+12*A*B^2+3*A^2*B) + s*(12*A*B^2+12*A^2*B+A^3)


/-- The saturated paired image has r−1 incidence equations and one section. -/
def pairedCuts (r l s : ℕ) : List (ℕ × ℕ) := List.replicate (r-1) (2,1) ++ [(l,s)]

local macro "cone_coefficients" : tactic => `(tactic|
  (simp [pairedCuts,coneCutDifference,shiftedConeBox,prod_range_succ,prodCoeff1,
    prodCoeff2,prodCoeff3,Polynomial.coeff_one,Polynomial.coeff_C,Polynomial.coeff_X,
    List.replicate_succ,Nat.factorial,ambientVolume,pairedVolume] <;> ring))

set_option maxHeartbeats 4000000 in
/-- The third (2,1)-difference of the free Hilbert
function has the stated normalized degree-five limit. -/
theorem ambientDifferenceLimit (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun k : ℕ => (120:ℝ) * coneCutDifference (coneBoxCount 4 (k*A) (k*B))
      [(2,1),(2,1),(2,1)] 0 0 / (k:ℝ)^5) atTop (𝓝 (ambientVolume A B)) := by
  apply coneCutLeadingLimit 4 5 A B ha hb (by decide)
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> cone_coefficients
  · cone_coefficients

set_option maxHeartbeats 4000000 in
/-- The coefficient count for a complete intersection with one
additional equation of bidegree (l,s) gives both paired volumes. -/
theorem pairedDifferenceLimit (r l s A B : ℕ) (hr : r = 2 ∨ r = 3) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun k : ℕ => (r.factorial:ℝ) * coneCutDifference (coneBoxCount r (k*A) (k*B))
      (pairedCuts r l s) 0 0 / (k:ℝ)^r) atTop (𝓝 (pairedVolume r l s A B)) := by
  rcases hr with rfl|rfl
  · apply coneCutLeadingLimit 2 2 A B ha hb (by decide)
    · intro i hi
      change i < 2 at hi
      interval_cases i <;> cone_coefficients
    · cone_coefficients
  · apply coneCutLeadingLimit 3 3 A B ha hb (by decide)
    · intro i hi
      change i < 3 at hi
      interval_cases i <;> cone_coefficients
    · cone_coefficients

end
end SquareFreeQuintic
