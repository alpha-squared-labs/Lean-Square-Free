/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.ProjectiveWindowJet

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
open scoped Classical

/-- Binomial expansion at a variable center, with each direction scaled
independently. This computes the ordinary monomial coefficient used by
the weighted Taylor determinant. -/
theorem windowBinomialCoefficient {σ : Type*} [Fintype σ] (b : σ → ℂ) (n : σ → ℕ) (m : σ →₀ ℕ) :
    (∏ i, (1+C (b i)*X i)^n i).coeff m = ∏ i, ((n i).choose (m i):ℂ)*(b i)^(m i) := by
  let f (i : σ) (k : ℕ) : ℂ := ((n i).choose k:ℂ)*(b i)^k
  have column (i : σ) : (1+C (b i)*X i)^n i =
      ∑ k : Fin (n i+1), C (f i k.val)*X i^k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => C (f i k)*X i^k),add_comm (1 : MvPolynomial σ ℂ),add_pow]
    apply sum_congr rfl
    intro k hk
    simp [f,mul_pow,map_pow,mul_comm,mul_left_comm]
  simp_rw [column]
  rw [Fintype.prod_sum,coeff_sum]
  have term (k : ∀ i, Fin (n i+1)) :
      (∏ i, C (f i (k i).val)*X i^(k i).val).coeff m =
        if (∀ i, m i = (k i).val) then ∏ i, f i (k i).val else 0 := by
    rw [prod_mul_distrib,← map_prod,coeff_C_mul,coeff_prod_X_pow]
    have eqn : m = Finsupp.indicator univ (fun i _ => (k i).val) ↔ ∀ i, m i = (k i).val := by
      simp [Finsupp.ext_iff]
    simp only [eqn,mul_ite,mul_one,mul_zero]
  simp_rw [term]
  by_cases bound : ∀ i, m i ≤ n i
  · let k : ∀ i, Fin (n i+1) := fun i => ⟨m i,Nat.lt_succ_of_le (bound i)⟩
    rw [sum_eq_single k]
    · simp [k,f]
    · intro j _ ne
      have miss : ¬∀ i, m i = (j i).val := fun eqn => ne (funext (fun i => Fin.ext ((eqn i).symm)))
      simp [miss]
    · simp
  · obtain ⟨i,bad⟩ := not_forall.mp bound
    have miss (j : ∀ i, Fin (n i+1)) : ¬∀ i, m i = (j i).val := fun eqn =>
      bad ((eqn i) ▸ Nat.le_of_lt_succ (j i).isLt)
    simp only [miss,ite_false,sum_const_zero]
    exact (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge bad)])).symm

/-- A direction column has no time factor. Its exponent is the cleared
exponent in each nonaxis coordinate; its constant coefficient is one. -/
def windowBinomialColumn {r l s : ℕ} (b : Fin r → ℂ) (e : ExponentBox (r+1) l s) :
    MvPolynomial (Option (Fin r)) ℂ :=
  ∏ i : Option (Fin r), (1+C (Option.elim' 1 b i)*X i)^Option.elim' 0 (fun j => (e j.succ).val) i

theorem windowBinomialColumnCoeff {r l s : ℕ} (b : Fin r → ℂ) (e : ExponentBox (r+1) l s)
    (m : Option (Fin r) →₀ ℕ) :
    (windowBinomialColumn b e).coeff m =
      if m none = 0 then (∏ j, ((e j.succ).val.choose (m (some j)):ℂ))*(∏ j, b j^m (some j)) else 0 := by
  rw [windowBinomialColumn,windowBinomialCoefficient,Fintype.prod_option]
  simp only [Option.elim'_none,Option.elim'_some,one_pow,mul_one,prod_mul_distrib]
  by_cases hx : m none = 0
  · simp [hx]
  · simp [hx,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hx)]

end
end SquareFreeQuintic
