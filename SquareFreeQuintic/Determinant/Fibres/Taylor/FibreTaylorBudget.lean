/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.JetMargin

/-! From the projected-base threshold to the finite weighted norm budget. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

/-- The cutoff saving, with `v = w^(r-1)` in dimension `r`. -/
abbrev fibreTaylorSaving (r ℓ mo : ℕ) (ε v W : ℝ) : ℝ :=
  let q := 1/(r:ℝ)
  let c := ((mo:ℝ)+ε)/((r.factorial:ℝ)*v)
  (c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2)

private theorem fibreTaylorSlack (r : ℕ) (hr : 0 < r) (v H ρ : ℝ) (mo : ℕ) (hv : 0 < v)
    (strict : mo = 0 ∨ H-(v/(mo:ℝ))^(1/(r:ℝ)) < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ H-(v/((mo:ℝ)+ε))^(1/(r:ℝ)) < ρ := by
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  by_cases hz : mo = 0
  · let g := max 1 (H-ρ+1)
    have gp : 0 < g := zero_lt_one.trans_le (le_max_left ..)
    let ε := v/g^r
    have ep : 0 < ε := by dsimp [ε]; positivity
    have ratio : v/((mo:ℝ)+ε) = g^r := by
      rw [hz,Nat.cast_zero,zero_add]
      dsimp only [ε]
      field_simp [hv.ne',gp.ne']
    refine ⟨ε,ep,?_⟩
    rw [ratio,←Real.rpow_natCast_mul gp.le, show (r:ℝ)*(1/(r:ℝ)) = 1 by field_simp [rp.ne'],
      Real.rpow_one]
    dsimp only [g]
    linarith [le_max_right (1:ℝ) (H-ρ+1)]
  · let f (ε : ℝ) := H-(v/((mo:ℝ)+ε))^(1/(r:ℝ))
    have denominator : ContinuousAt (fun ε : ℝ => (mo:ℝ)+ε) 0 := continuous_const.continuousAt.add continuous_id.continuousAt
    have nonzero : (mo:ℝ)+(0:ℝ) ≠ 0 := by simpa using (Nat.cast_ne_zero.mpr hz : (mo:ℝ) ≠ 0)
    have fraction : ContinuousAt (fun ε : ℝ => v/((mo:ℝ)+ε)) 0 := continuous_const.continuousAt.div denominator nonzero
    have power : ContinuousAt (fun t : ℝ => t^(1/(r:ℝ))) (v/((mo:ℝ)+0)) :=
      Real.continuousAt_rpow_const _ _ (Or.inr (one_div_nonneg.mpr rp.le))
    have saving : ContinuousAt (fun ε : ℝ => (v/((mo:ℝ)+ε))^(1/(r:ℝ))) 0 :=
      power.comp_of_eq (f := fun ε : ℝ => v/((mo:ℝ)+ε)) fraction rfl
    have cont : ContinuousAt f 0 := continuous_const.continuousAt.sub saving
    have atZero : f 0 < ρ := by simpa only [f,add_zero] using strict.resolve_left hz
    have near : ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε < ρ := (cont.tendsto.eventually_lt_const atZero).filter_mono nhdsWithin_le_nhds
    have positive : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    exact (Filter.Eventually.and positive near).exists

/-- Given the section lengths along the chosen ray, a strict margin selects
the positive Taylor slack before the linear jet error is fixed. -/
theorem fibreFiniteTaylorBudget (r : ℕ) (hr : 0 < r) (V h ρ v : ℝ) (mo : ℕ) (hV : 0 < V) (hv : 0 < v)
    (A : ℕ → ℝ) (length : ℕ → ℕ) (large : Tendsto A atTop atTop)
    (volume : Tendsto (fun n => (r.factorial:ℝ)*(length n:ℝ)/(A n)^r) atTop (𝓝 V))
    (strict : mo = 0 ∨ (1+1/(r:ℝ))*h/V^(1/(r:ℝ))-(v/(mo:ℝ))^(1/(r:ℝ)) < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ, ∀ᶠ n : ℕ in atTop,
      (length n:ℝ)*A n*h-fibreTaylorSaving r (length n) mo ε v W < ρ*monomialWeight r (length n) := by
  obtain ⟨ε,hε,gap⟩ := fibreTaylorSlack r hr v ((1+1/(r:ℝ))*h/V^(1/(r:ℝ))) ρ mo hv strict
  let m := (mo:ℝ)+ε
  let g := (v/m)^(1/(r:ℝ))
  have mp : 0 < m := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hε
  have ratio : 0 < v/m := div_pos hv mp
  have gp : 0 < g := Real.rpow_pos_of_pos ratio _
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have power : g^r = v/m := by
    dsimp only [g]
    rw [←Real.rpow_mul_natCast ratio.le, show (1/(r:ℝ))*(r:ℝ) = 1 by field_simp [rp.ne'], Real.rpow_one]
  have coeff : 1/((r.factorial:ℝ)*g^r) = m/((r.factorial:ℝ)*v) := by
    rw [power]
    field_simp [mp.ne',hv.ne', (Nat.cast_pos.mpr (Nat.factorial_pos r) : (0:ℝ) < r.factorial).ne']
  have strict' : (1+1/(r:ℝ))*(h-0*0)/V^(1/(r:ℝ))-g < ρ := by
    simpa only [zero_mul,sub_zero] using gap
  refine ⟨ε,hε,fun W => ?_⟩
  have finite := jetCuttingMargin r hr V g h 0 0 ρ W hV gp A length (fun _ => 0)
    large volume tendsto_const_nhds strict'
  filter_upwards [finite] with n hcut
  simpa only [fibreTaylorSaving,coeff,zero_mul,sub_zero,m] using hcut

/-- The specialization of the finite budget to a surface base. -/
theorem fibreSurfaceFiniteTaylorBudget (V h ρ w : ℝ) (mo : ℕ) (hV : 0 < V) (hw : 0 < w)
    (A : ℕ → ℝ) (length : ℕ → ℕ) (large : Tendsto A atTop atTop)
    (volume : Tendsto (fun n => 6*(length n:ℝ)/(A n)^3) atTop (𝓝 V))
    (strict : mo = 0 ∨ (1+1/(3:ℝ))*h/V^(1/3:ℝ)-(w^2/(mo:ℝ))^(1/3:ℝ) < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ, let c := ((mo:ℝ)+ε)/(6*w^2)
      ∀ᶠ n : ℕ in atTop, let L := (length n:ℝ)
      L*A n*h-((c⁻¹)^(1/3:ℝ)*L^((1/3:ℝ)+1)/((1/3:ℝ)+1)-L*(W+2)) <
        ρ*(monomialWeight 3 (length n):ℝ) := by
  simpa only [fibreTaylorSaving, show (3:ℕ).factorial = 6 from rfl, Nat.cast_ofNat] using
    fibreFiniteTaylorBudget 3 (by decide) V h ρ (w^2) mo hV (pow_pos hw _) A length large volume strict

end
end SquareFreeQuintic
