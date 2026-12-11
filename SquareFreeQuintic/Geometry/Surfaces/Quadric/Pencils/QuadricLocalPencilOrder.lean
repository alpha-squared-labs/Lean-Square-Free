/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic

/-! Dividing the actual time pencil by its common order on a ruling line. -/

@[expose] public section
namespace SquareFreeQuintic

open IsDiscreteValuationRing

private theorem pencilCommonFactor {R : Type*} [CommRing R] (N L N₀ L₀ : R)
    (primitive : IsUnit N ∨ IsUnit L) (compat : N * L₀ = N₀ * L) :
    ∃ f : R, N₀ = f*N ∧ L₀ = f*L := by
  rcases primitive with ⟨u,rfl⟩|⟨u,rfl⟩
  · refine ⟨N₀*(↑u⁻¹:R),by simp [mul_assoc],?_⟩
    calc
      L₀ = ((u:R)*L₀)*(↑u⁻¹:R) := by rw [mul_comm (u:R) L₀,mul_assoc]; simp
      _ = (N₀*(↑u⁻¹:R))*L := by rw [compat]; ring
  · refine ⟨L₀*(↑u⁻¹:R),?_,by simp [mul_assoc]⟩
    calc
      N₀ = (N₀*(u:R))*(↑u⁻¹:R) := by simp [mul_assoc]
      _ = (L₀*(↑u⁻¹:R))*N := by rw [← compat]; ring

/-- On a reduced component of a coordinate section, removing the common
order (c) from the original product pencil leaves a root member divisible
by the local parameter to order at least (2-c). -/
theorem quadricLocalPencilRootOrder {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x y θ : Fin 5 → R) (i q : Fin 5) (uniformizer : Irreducible (x i))
    (off : ∀ j, j ≠ i → IsUnit (x j)) (pivot : y q = 1) (N L N₀ L₀ : R)
    (primitive : IsUnit N ∨ IsUnit L) (compat : N*L₀ = N₀*L)
    (root : ∀ j, N₀ - θ j*L₀ = x j^2*y j) :
    let c := (min (IsDiscreteValuationRing.addVal R N₀) (IsDiscreteValuationRing.addVal R L₀)).toNat
    c ≤ 2 ∧ (x i)^(2-c) ∣ N - θ i*L := by
  let v := addVal R
  have commonOrder (j : Fin 5) : min (v N₀) (v L₀) ≤ v (N₀ - θ j*L₀) := by
    rw [sub_eq_add_neg,← neg_mul]
    apply le_trans _ (addVal_add (a := N₀) (b := (-θ j)*L₀))
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by
      rw [addVal_mul]
      exact le_add_of_nonneg_left bot_le))
  have atPivot : v (x q^2*y q) ≤ 2 := by
    rw [pivot,mul_one]
    by_cases h : q = i
    · rw [h,uniformizer.addVal_pow]
      rfl
    · simp [v,addVal_eq_zero_iff.mpr (off q h)]
  let d := min (v N₀) (v L₀)
  let c := d.toNat
  have dLe : d ≤ 2 := (commonOrder q).trans ((congrArg v (root q)).symm ▸ atPivot)
  have finite : d ≠ ⊤ := ne_of_lt (dLe.trans_lt (ENat.natCast_lt_top 2))
  have cast : (c:ℕ∞) = d := ENat.natCast_toNat finite
  have small : c ≤ 2 := ENat.toNat_le_of_le_natCast dLe
  obtain ⟨f,eqN,eqL⟩ := pencilCommonFactor N L N₀ L₀ primitive compat
  have factorValue : d = v f := by
    change min (v N₀) (v L₀) = v f
    rw [eqN,eqL,addVal_mul,addVal_mul]
    rcases primitive with hn|hl
    · rw [show v N = 0 from addVal_eq_zero_iff.mpr hn,add_zero,min_eq_left (le_add_right le_rfl)]
    · rw [show v L = 0 from addVal_eq_zero_iff.mpr hl,add_zero,min_eq_right (le_add_right le_rfl)]
  have fact : N₀ - θ i*L₀ = f*(N-θ i*L) := by rw [eqN,eqL]; ring
  have twice : (2:ℕ∞) ≤ d+v (N-θ i*L) := by
    have h : (2:ℕ∞) ≤ v (x i^2*y i) := by
      rw [addVal_mul,uniformizer.addVal_pow]
      exact le_add_right le_rfl
    rwa [← root i,fact,addVal_mul,← factorValue] at h
  refine ⟨small,addVal_le_iff_dvd.mp ?_⟩
  rw [uniformizer.addVal_pow]
  apply (ENat.add_le_add_iff_left finite).mp
  have whole : d + ((2-c:ℕ):ℕ∞) = 2 := by
    rw [← cast,← Nat.cast_add,Nat.add_sub_of_le small]
    rfl
  exact whole.le.trans twice

end SquareFreeQuintic
