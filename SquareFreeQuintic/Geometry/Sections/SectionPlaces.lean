/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.RightLinear.QuarticExternalChart
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Map
import Mathlib.Tactic

/-! Orders of the function n − θ at the places of the two charts. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter TauCeti
open scoped Topology
noncomputable section

/-- Finite places divide the numerator with multiplicity at most one.
At infinity the possible zero has order at most the one-degree drop. -/
theorem externalSectionOrder {k : Type*} [Field k] (F B : k[X]) (sF : F.Separable)
    (hdeg : B.natDegree ≤ F.natDegree + 1) (hB : B ≠ 0) (p : Place k (RatFunc k)) :
    p.ord (algebraMap k[X] (RatFunc k) F / algebraMap k[X] (RatFunc k) B) ≤ 1 := by
  classical
  rw [p.ord_div (RatFunc.algebraMap_ne_zero sF.ne_zero) (RatFunc.algebraMap_ne_zero hB)]
  rcases p.eq_infty_or_exists_eq_adicOfIrreducible with rfl | ⟨q,hq,rfl⟩
  · rw [Place.ord_infty,Place.ord_infty,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    omega
  · rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq sF.squarefree,
      Place.ord_adicOfIrreducible_algebraMap hq]
    split <;> omega

/-- The complementary chart forces a zero of order at least two as soon as
the coefficient of n is a unit at the coordinate origin. -/
theorem complementarySectionOrder {k : Type*} [Field k] (F B : k[X]) (hF : F ≠ 0)
    (h2 : X^2 ∣ F) (hB : B.coeff 0 ≠ 0) :
    (Place.adicOfIrreducible (irreducible_X (R := k))).ord
      (algebraMap k[X] (RatFunc k) F / algebraMap k[X] (RatFunc k) B) ≥ 2 := by
  have bne : B ≠ 0 := by rintro rfl; simp at hB
  have hb : ¬ X ∣ B := by rwa [X_dvd_iff]
  have fm : FiniteMultiplicity X F := .of_not_isUnit irreducible_X.not_isUnit hF
  rw [Place.ord_div _ (RatFunc.algebraMap_ne_zero hF) (RatFunc.algebraMap_ne_zero bne),
    Place.ord_adicOfIrreducible_algebraMap,Place.ord_adicOfIrreducible_algebraMap,
    multiplicity_eq_zero_of_not_dvd hb,Nat.cast_zero,sub_zero]
  exact_mod_cast fm.pow_dvd_iff_le_multiplicity.mp h2

/-- An isomorphism of shared function fields preserves the order at the
place carried from the complementary chart. -/
theorem incompatibleSectionCharts {k : Type*} [Field k] (e : RatFunc k ≃ₐ[k] RatFunc k)
    (F B H D : k[X]) (hF : F.Separable) (deg : B.natDegree ≤ F.natDegree + 1)
    (hB : B ≠ 0) (hH : H ≠ 0) (h2 : X^2 ∣ H) (hD : D.coeff 0 ≠ 0) :
    e (algebraMap k[X] (RatFunc k) H / algebraMap k[X] (RatFunc k) D) ≠
      algebraMap k[X] (RatFunc k) F / algebraMap k[X] (RatFunc k) B := by
  let p := Place.adicOfIrreducible (irreducible_X (R := k))
  have low := complementarySectionOrder H D hH h2 hD
  have up := externalSectionOrder F B hF deg hB (p.map e)
  intro eqn
  rw [← eqn,Place.ord_map_apply] at up
  change 2 ≤ p.ord _ at low
  omega

/-- Use the external weights for the numerator and weight one in every row
for the coefficient of n. This gives the order bound for the actual pair
of polynomials in the two shared variables. -/
theorem exceptionalExternalOrders (P : ℕ → BiPoly 4) (hP : ∀ t, bidegree (P t) 4 1)
    (z : ℕ → Fin 4 → ℂ) (q : Fin 4 → ℂ) (hq : q 0 ≠ 0 ∧ q 1 ≠ 0)
    (scale : ℕ → ℂ) (v : ExponentBox 4 4 1 → ℂ) {a : ℂ} (ha : a ≠ 0)
    (hlim : ∀ e, Tendsto (fun t => scale t * boundaryCoefficient (P t) (z t)
      (exponent (l := 4) (s := 1) e)) atTop (𝓝 (v e)))
    (he : ∀ c, v (homogeneousJetColumn c) = a*(orderSevenExceptionalVector c : ℂ)) :
    let k := FractionRing ℂ[X][X]
    let A (t : ℕ) (w : Fin 4 → ℂ) := (externalParameterPolynomial (P t) (z t) w (scale t)).map
      (algebraMap ℂ[X][X] k)
    ∀ᶠ t in atTop, ∀ p : Place k (RatFunc k),
      p.ord (algebraMap k[X] (RatFunc k) (A t q) / algebraMap k[X] (RatFunc k) (A t (fun _ => 1))) ≤ 1 := by
  intro k A
  filter_upwards [exceptionalExternalGeneric P hP z q hq scale v ha hlim he,
    exceptionalExternalGeneric P hP z (fun _ => 1) ⟨one_ne_zero,one_ne_zero⟩ scale v ha hlim he]
    with t hf hb p
  change 5 ≤ (A t q).natDegree ∧ _ at hf
  change 5 ≤ (A t (fun _ => 1)).natDegree ∧ (A t (fun _ => 1)).natDegree ≤ 6 ∧ _ at hb
  apply externalSectionOrder (A t q) (A t (fun _ => 1)) hf.2.2.2 (by have := hf.1; have := hb.2.1; omega)
  intro zero
  exact hb.2.2.1 (by change (A t (fun _ => 1)).coeff 0 = 0; rw [zero,coeff_zero])

end
end SquareFreeQuintic
