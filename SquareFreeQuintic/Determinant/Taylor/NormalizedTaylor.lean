/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetFamily
public import SquareFreeQuintic.Determinant.Taylor.PairedTaylor

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
open scoped Classical

/-- The ℓ¹ normalization is a single scalar for the entire relation. -/
def normalizedTaylorCoefficients {σ : Type*} (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : ℂ :=
  Q.coeff m / ((∑ b ∈ Q.support, ‖Q.coeff b‖ : ℝ) : ℂ)

theorem normalizedTaylorNormSum {σ : Type*} {Q : MvPolynomial σ ℂ} (ne : Q ≠ 0)
    {T : Finset (σ →₀ ℕ)} (support : Q.support ⊆ T) : ∑ m ∈ T, ‖normalizedTaylorCoefficients Q m‖ = 1 := by
  let N := ∑ b ∈ Q.support, ‖Q.coeff b‖
  obtain ⟨m,hm⟩ := MvPolynomial.ne_zero_iff.mp ne
  have positive : 0 < N := (norm_pos_iff.mpr hm).trans_le (single_le_sum (fun b _ => norm_nonneg (Q.coeff b))
    (MvPolynomial.mem_support_iff.mpr hm))
  have sums : ∑ m ∈ T, ‖Q.coeff m‖ = N := by
    apply Eq.symm
    exact sum_subset support fun a _ ha => by simp [notMem_support_iff.mp ha]
  simp only [normalizedTaylorCoefficients,norm_div,Complex.norm_real,Real.norm_eq_abs]
  change ∑ m ∈ T, ‖Q.coeff m‖ / |N| = 1
  rw [← sum_div,sums,abs_of_pos positive,div_self positive.ne']

/-- Polynomial zeros survive normalization, also when the coefficients have
been rescaled by the time parameter. -/
theorem normalizedTaylorAtZero {σ : Type*} [Fintype σ] (Q : MvPolynomial σ ℂ) (z : σ → ℂ)
    (zero : eval z Q = 0) : (∑' m, taylorTerm (jetSeries (normalizedTaylorCoefficients Q)) z m) = 0 := by
  have outside (m) (hm : m ∉ Q.support) : taylorTerm (jetSeries (normalizedTaylorCoefficients Q)) z m = 0 := by
    change Q.coeff m / _ * _ = 0
    rw [notMem_support_iff.mp hm,zero_div,zero_mul]
  rw [tsum_eq_sum outside]
  let N : ℂ := ((∑ b ∈ Q.support, ‖Q.coeff b‖ : ℝ) : ℂ)
  calc
    _ = (∑ m ∈ Q.support, Q.coeff m*∏ i, z i^(m i))/N := by
      rw [sum_div]
      apply sum_congr rfl
      intro m _
      change Q.coeff m/N*_ = _
      ring
    _ = 0 := by rw [← MvPolynomial.eval_eq',zero,zero_div]

/-- Every coefficientwise limit of nonzero normalized polynomials with
a common finite support has norm sum one on that support. On any fixed
positive polyradius it has bounded absolute coefficient mass, independently
of the original sizes of the coefficients. -/
theorem finiteNormalizedTaylor {σ : Type*} [Fintype σ] (S : Set (MvPolynomial σ ℂ)) (T : Finset (σ →₀ ℕ))
    (bounded : ∀ Q ∈ S, Q ≠ 0 ∧ Q.support ⊆ T) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) :
    let V := normalizedTaylorCoefficients '' S
    ∀ v ∈ closure V, (∀ m ∉ T, v m = 0) ∧ (∑ m ∈ T, ‖v m‖ = 1) ∧
      Summable (taylorMajorant (jetSeries v) R) ∧ (∑' m, taylorMajorant (jetSeries v) R m) ≤
        ∑ m ∈ T, ∏ i, R i^(m i) := by
  intro V v hv
  have outside (m) (hm : m ∉ T) : v m = 0 := by
    have cont : Continuous (fun a : (σ →₀ ℕ) → ℂ => a m) := continuous_apply m
    have closed : IsClosed {a : (σ →₀ ℕ) → ℂ | a m = (0:ℂ)} := isClosed_eq cont continuous_const
    apply closure_minimal (s := V) _ closed hv
    rintro _ ⟨Q,hQ,rfl⟩
    change normalizedTaylorCoefficients Q m = 0
    simp [normalizedTaylorCoefficients,notMem_support_iff.mp (fun h => hm ((bounded Q hQ).2 h))]
  have normsum : ∑ m ∈ T, ‖v m‖ = 1 := by
    have cont : Continuous fun a : (σ →₀ ℕ) → ℂ => ∑ m ∈ T, ‖a m‖ := by fun_prop
    apply closure_minimal (t := {a | ∑ m ∈ T, ‖a m‖ = 1}) _ (isClosed_eq cont continuous_const) hv
    rintro _ ⟨Q,hQ,rfl⟩
    exact normalizedTaylorNormSum (bounded Q hQ).1 (bounded Q hQ).2
  have van (m) (hm : m ∉ T) : taylorMajorant (jetSeries v) R m = 0 := by
    change ‖v m‖*_ = 0; rw [outside m hm,norm_zero,zero_mul]
  have finite : (Function.support (taylorMajorant (jetSeries v) R)).Finite :=
    T.finite_toSet.subset fun m h => by_contra fun hm => h (van m hm)
  refine ⟨outside,normsum,summable_of_hasFiniteSupport finite,?_⟩
  rw [tsum_eq_sum van]
  apply sum_le_sum
  intro m hm
  have le := (single_le_sum (fun a _ => norm_nonneg (v a)) hm).trans_eq normsum
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => pow_nonneg (pos i) _) le

end
end SquareFreeQuintic
