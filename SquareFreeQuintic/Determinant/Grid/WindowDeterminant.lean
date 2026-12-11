/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.WindowHeights
public import SquareFreeQuintic.Determinant.Columns.IntegralPairedColumns
public import SquareFreeQuintic.Determinant.Grid.ConjugateDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix NumberField
noncomputable section

/-- The product of the two original pivot powers over the rows. The two
height constants and the bidegree are fixed, while both exponents may vary. -/
theorem windowPivotProduct {ℓ : ℕ} (l b : ℕ) {X H J a v : ℝ} (hx : 0 < X)
    (hH : 0 ≤ H) (α β : Fin ℓ → ℂ)
    (left : ∀ i, ‖α i‖ ≤ H*X^a) (right : ∀ i, ‖β i‖ ≤ J*X^v) :
    ‖∏ i, α i^l*β i^b‖ ≤ (H^l*J^b)^ℓ * X^((ℓ:ℝ)*((l:ℝ)*a+(b:ℝ)*v)) := by
  rw [norm_prod]
  have bound := prod_le_prod₀ (s := (univ : Finset (Fin ℓ))) (fun i _ => norm_nonneg (α i^l*β i^b))
    (g := fun _ => (H*X^a)^l*(J*X^v)^b) (fun i _ => by
      rw [norm_mul,norm_pow,norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (left i) _) (pow_le_pow_left₀ (norm_nonneg _) (right i) _)
        (by positivity) (by positivity))
  apply bound.trans_eq
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [show (ℓ:ℝ)*((l:ℝ)*a+(b:ℝ)*v) = (a*(l:ℝ)+v*(b:ℝ))*(ℓ:ℝ) by ring,
    Real.rpow_mul_natCast hx.le, Real.rpow_add hx, Real.rpow_mul_natCast hx.le, Real.rpow_mul_natCast hx.le]
  ring

/-- The root factor restored in the integral columns is uniformly bounded
over all submenus of the fixed bidegree. -/
theorem filteredRootPowerBound {h A B ℓ : ℕ} (e : Fin ℓ → FilteredSectionIndex h A B)
    (z : ℂ) (R : ℝ) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖z^(∑ i, (e i).1.val)‖ ≤ R^(ℓ*min (A/2) B) := by
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg z) hz _).trans (pow_le_pow_right₀ hR ?_)
  simpa using sum_le_sum (s := (univ : Finset (Fin ℓ)))
    (g := fun _ => min (A/2) B) (fun i _ => Nat.le_of_lt_succ (e i).1.isLt)

/-- The finite-degree comparison underlying. At each embedding the input
consists of the normalized determinant estimate and the two pivot height
bounds. A fixed exponent gap gives one starting scale for all prime
products, slopes, filtration orders, representatives and embedded charts. -/
theorem windowMinorNormCut {L : Type*} [Field L] [NumberField L] {h A B n ℓ : ℕ}
    (w : ℕ) (H J R C δ : ℝ) (hH : 0 < H) (hJ : 0 < J) (hR : 1 ≤ R) (hC : 0 < C) (gap : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (Q : ℕ) (a v saving ρ : ℝ), X^ρ ≤ Q →
      (ℓ:ℝ)*(((A+n:ℕ):ℝ)*a+((B+n:ℕ):ℝ)*v)-saving+δ ≤ ρ*w →
      ∀ (M : Matrix (Fin ℓ) (Fin ℓ) (RingOfIntegers L)) (e : Fin ℓ → FilteredSectionIndex h A B),
        (∀ σ : L →+* ℂ, ∃ (α β : Fin ℓ → ℂ) (z N : ℂ),
          σ (M.det:L) = (∏ i, α i^(A+n)*β i^(B+n))*z^(∑ i, (e i).1.val)*N ∧
          (∀ i, ‖α i‖ ≤ H*X^a) ∧ (∀ i, ‖β i‖ ≤ J*X^v) ∧ ‖z‖ ≤ R ∧ ‖N‖ ≤ C*X^(-saving)) →
        (Algebra.norm ℤ M.det).natAbs < Q^(Module.finrank ℚ L*w) := by
  let K := (H^(A+n)*J^(B+n))^ℓ*R^(ℓ*min (A/2) B)*C
  have rp := zero_lt_one.trans_le hR
  have kp : 0 < K := by dsimp [K]; positivity
  filter_upwards [(tendsto_rpow_atTop gap).eventually_gt_atTop K,eventually_ge_atTop (1:ℝ)] with X hg hx Q a v saving ρ prime margin M e charts
  have xp := zero_lt_one.trans_le hx
  let b := (ℓ:ℝ)*(((A+n:ℕ):ℝ)*a+((B+n:ℕ):ℝ)*v)
  apply normCutOfConjugateBounds M Q w (K*X^(b-saving)) (by positivity)
  · calc
      K*X^(b-saving) < X^(b-saving)*X^δ := by rw [mul_comm K]; gcongr
      _ = X^(b-saving+δ) := (Real.rpow_add xp ..).symm
      _ ≤ X^(ρ*(w:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx margin
      _ ≤ (Q:ℝ)^w := by rw [Real.rpow_mul_natCast xp.le]; exact pow_le_pow_left₀ (Real.rpow_nonneg xp.le _) prime _
  · intro σ
    obtain ⟨α,β,z,N,eqn,la,rb,root,det⟩ := charts σ
    rw [eqn,norm_mul,norm_mul]
    have rows := windowPivotProduct (A+n) (B+n) xp hH.le α β la rb
    have roots := filteredRootPowerBound e z R hR root
    apply (mul_le_mul (mul_le_mul rows roots (norm_nonneg _) (by positivity)) det (norm_nonneg _) (by positivity)).trans_eq
    rw [sub_eq_add_neg,Real.rpow_add xp]
    dsimp only [K,b]
    ring

end
end SquareFreeQuintic
