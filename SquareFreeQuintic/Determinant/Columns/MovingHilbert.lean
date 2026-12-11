/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.JetMargin
import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
open scoped Topology
noncomputable section

/-- All sufficiently large degrees work for the entire Hilbert family if
each sequence of branches has the stated uniform ray asymptotics. -/
theorem uniformHilbertMultiplicityBudget {r : ℕ} (k : ℕ) (hk : 0 < k) (overhead : ℝ) (hr : 0 < r) (S : Set (ℕ → ℕ → ℕ)) (V : ℝ → ℝ → ℝ)
    (rays : ∀ H : ℕ → ℕ → ℕ → ℕ, (∀ m, H m ∈ S) → MovingHilbertRays r V H)
    (mono : ∀ H ∈ S, ∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b')
    (cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2)) (hom : ∀ c a b, V (c*a) (c*b) = c^r*V a b)
    (positive : ∀ {x y}, 0 < x → 0 < y → 0 < V x y)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ)
    (strict : jointThreshold r (V 1 ((b:ℝ)/a)) h ξ (filtrationMean V ((b:ℝ)/a)) w Dξ/(k:ℝ)^(1/(r:ℝ)) < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ H ∈ S, hilbertMultiplicityBudget r k overhead h ξ w Dξ ρ H (m*a) (m*b) := by
  classical
  by_cases existsH : S.Nonempty
  · let pick (m : ℕ) : ℕ → ℕ → ℕ := if bad : ∃ H ∈ S, ¬ hilbertMultiplicityBudget r k overhead h ξ w Dξ ρ H (m*a) (m*b)
      then bad.choose else existsH.choose
    have member (m) : pick m ∈ S := by dsimp [pick]; split <;> rename_i h <;> first | exact h.choose_spec.1 | exact existsH.choose_spec
    have estimate := movingMultiplicityMargin r k hk overhead hr V (rays pick member)
      (fun m {_ _ _ _} h₁ h₂ => mono _ (member m) h₁ h₂) cont hom positive a b ha hb h ξ w Dξ ρ hξ hw hD strict
    filter_upwards [estimate] with m good
    by_contra! bad
    exact bad.choose_spec.2 (by simpa [pick,bad] using good)
  · exact .of_forall fun _ H h => (existsH ⟨H,h⟩).elim

/-- All sufficiently large degrees work for the entire Hilbert family if
each sequence of branches has the stated uniform ray asymptotics. -/
theorem uniformHilbertJetBudget {r : ℕ} (hr : 0 < r) (S : Set (ℕ → ℕ → ℕ)) (V : ℝ → ℝ → ℝ)
    (rays : ∀ H : ℕ → ℕ → ℕ → ℕ, (∀ m, H m ∈ S) → MovingHilbertRays r V H)
    (mono : ∀ H ∈ S, ∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b')
    (cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2)) (hom : ∀ c a b, V (c*a) (c*b) = c^r*V a b)
    (positive : ∀ {x y}, 0 < x → 0 < y → 0 < V x y)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ)
    (strict : jointThreshold r (V 1 ((b:ℝ)/a)) h ξ (filtrationMean V ((b:ℝ)/a)) w Dξ < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ H ∈ S, hilbertJetBudget r h ξ w Dξ ρ H (m*a) (m*b) := by
  have cut := uniformHilbertMultiplicityBudget 1 one_pos 0 hr S V rays mono cont hom positive
    a b ha hb h ξ w Dξ ρ hξ hw hD (by simpa using strict)
  simpa only [hilbertMultiplicityBudget,hilbertJetBudget,Nat.cast_one,one_mul,mul_zero,add_zero] using cut

private theorem normalizedChoose (r s : ℕ) :
    Tendsto (fun n : ℕ => (r.factorial:ℝ)*((n-s+r).choose r : ℝ)/(n:ℝ)^r) atTop (𝓝 1) := by
  let factor (i n : ℕ) := (1:ℝ)+((1+i:ℕ)- (s:ℝ))*(n:ℝ)⁻¹
  have term (i) : Tendsto (factor i) atTop (𝓝 1) := by
    have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [factor] using (tendsto_const_nhds (x := (1:ℝ))).add (inv.const_mul (((1+i:ℕ):ℝ)-s))
  have prod := tendsto_finsetProd (range r) (fun i _ => term i)
  simp only [prod_const_one] at prod
  apply prod.congr'
  filter_upwards [eventually_ge_atTop s,eventually_gt_atTop 0] with n ns pos
  have nz : (n:ℝ) ≠ 0 := by positivity
  have rewriteTerm (i : ℕ) : factor i n = ((n-s+1+i:ℕ):ℝ)/(n:ℝ) := by
    dsimp [factor]; push_cast [Nat.cast_sub ns]; field_simp; ring
  simp_rw [rewriteTerm]
  rw [prod_div_distrib,prod_const,card_range,← Nat.cast_prod,← Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]

/-- The two binomial bounds of revised on each positive ray imply uniform
moving-ray convergence. The embedding degree can depend on the ray
but is fixed across all branches in the given mixed-degree class. -/
theorem movingHilbertRaysOfBinomial {r : ℕ} {V : ℝ → ℝ → ℝ} {H : ℕ → ℕ → ℕ → ℕ}
    (bounds : ∀ a b : ℕ, 0 < a → 0 < b → ∃ e : ℕ, 0 < e ∧ (e:ℝ) = V a b ∧
      ∀ m M : ℕ, e ≤ M →
        e*(M-e+1+r).choose r ≤ H m (a*M) (b*M) ∧ H m (a*M) (b*M) ≤ e*(M+r).choose r) :
    MovingHilbertRays r V H := by
  intro a b ha hb k hk
  obtain ⟨e,ep,val,bnd⟩ := bounds a b ha hb
  have limit (s : ℕ) : Tendsto (fun m : ℕ => (r.factorial:ℝ)*(e*((k m-s+r).choose r):ℕ)/(k m:ℝ)^r)
      atTop (𝓝 (V a b)) := by
    rw [← val]
    simpa only [Function.comp_apply,Nat.cast_mul,mul_one,mul_div_assoc,mul_left_comm] using ((normalizedChoose r s).comp hk).const_mul (e:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limit (e-1)) (limit 0)
  · filter_upwards [hk.eventually_ge_atTop e] with m large
    have eqn : k m-(e-1) = k m-e+1 := by omega
    rw [eqn]
    gcongr
    exact (bnd m _ large).1
  · filter_upwards [hk.eventually_ge_atTop e] with m large
    simp only [Nat.sub_zero]
    gcongr
    exact (bnd m _ large).2

end
end SquareFreeQuintic
