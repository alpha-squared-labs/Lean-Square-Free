/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.WeightedTaylor
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolutely convergent Taylor series on a fixed polydisc. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Finsupp
open scoped Classical
noncomputable section

private theorem taylorMajorant_nonneg {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℂ)
    (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (m : σ →₀ ℕ) : 0 ≤ taylorMajorant F R m :=
  mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (pos i) _)

private theorem norm_taylorTerm_le {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℂ)
    (R : σ → ℝ) (z : σ → ℂ) (box : ∀ i, ‖z i‖ ≤ R i) (m : σ →₀ ℕ) :
    ‖taylorTerm F z m‖ ≤ taylorMajorant F R m := by
  simp only [taylorTerm,taylorMajorant,norm_mul,norm_prod,norm_pow]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (box i) _)) (norm_nonneg _)

/-- The coefficient mass and value of a single monomial on a polydisc. -/
theorem taylorSeriesMonomial {σ : Type*} [Fintype σ] (m : σ →₀ ℕ) (c : ℂ) (R : σ → ℝ) :
    let F := MvPowerSeries.monomial m c
    Summable (taylorMajorant F R) ∧ (∑' a, taylorMajorant F R a) = ‖c‖*∏ i, R i^(m i) ∧
      ∀ z : σ → ℂ, (∑' a, taylorTerm F z a) = c*∏ i, z i^(m i) := by
  intro F
  have outside (a : σ →₀ ℕ) (ha : a ≠ m) : F.coeff a = 0 := MvPowerSeries.coeff_monomial_ne ha c
  have majorZero (a) (ha : a ≠ m) : taylorMajorant F R a = 0 := by rw [taylorMajorant,outside a ha,norm_zero,zero_mul]
  have finite : (Function.support (taylorMajorant F R)).Finite :=
    (Set.finite_singleton m).subset fun _ h => by_contra fun hin => h (majorZero _ hin)
  refine ⟨summable_of_hasFiniteSupport finite,?_,fun z => ?_⟩
  · rw [tsum_eq_single m majorZero,taylorMajorant,MvPowerSeries.coeff_monomial_same]
  · rw [tsum_eq_single m (fun a ha => by rw [taylorTerm,outside a ha,zero_mul]),taylorTerm,
      MvPowerSeries.coeff_monomial_same]

/-- Addition preserves absolute convergence and adds the values. -/
theorem taylorSeriesAdd {σ : Type*} [Fintype σ] (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i)
    (F G : MvPowerSeries σ ℂ) (f : Summable (taylorMajorant F R)) (g : Summable (taylorMajorant G R)) :
    Summable (taylorMajorant (F+G) R) ∧
      (∑' a, taylorMajorant (F+G) R a) ≤ (∑' a, taylorMajorant F R a)+(∑' a, taylorMajorant G R a) ∧
      ∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ R i) →
        (∑' a, taylorTerm (F+G) z a) = (∑' a, taylorTerm F z a)+(∑' a, taylorTerm G z a) := by
  have le (m) : taylorMajorant (F+G) R m ≤ taylorMajorant F R m+taylorMajorant G R m := by
    simp only [taylorMajorant,map_add,← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le ..) (prod_nonneg fun i _ => pow_nonneg (pos i) _)
  have summ := Summable.of_nonneg_of_le (taylorMajorant_nonneg (F+G) R pos) le (f.add g)
  refine ⟨summ,(summ.tsum_le_tsum le (f.add g)).trans_eq (f.tsum_add g),fun z box => ?_⟩
  have hs (P) (h : Summable (taylorMajorant P R)) : Summable (taylorTerm P z) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_taylorTerm_le P R z box) h).of_norm
  simpa only [taylorTerm,map_add,add_mul] using (hs F f).tsum_add (hs G g)

private theorem taylorPowers_add {σ A : Type*} [Fintype σ] [CommMonoid A]
    (z : σ → A) (a b : σ →₀ ℕ) : (∏ i, z i^((a+b) i)) = (∏ i, z i^(a i))*(∏ i, z i^(b i)) := by
  simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]

/-- Absolute convergence on a fixed polydisc is closed under the
Cauchy product, with the product of the two masses as an upper bound. -/
theorem taylorSeriesMul {σ : Type*} [Fintype σ] (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i)
    (F G : MvPowerSeries σ ℂ) (f : Summable (taylorMajorant F R)) (g : Summable (taylorMajorant G R)) :
    Summable (taylorMajorant (F*G) R) ∧
      (∑' a, taylorMajorant (F*G) R a) ≤ (∑' a, taylorMajorant F R a)*(∑' a, taylorMajorant G R a) ∧
      ∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ R i) →
        (∑' a, taylorTerm (F*G) z a) = (∑' a, taylorTerm F z a)*(∑' a, taylorTerm G z a) := by
  let D (a : σ →₀ ℕ) := ∑ b ∈ antidiagonal a, taylorMajorant F R b.1*taylorMajorant G R b.2
  have prodSumm := f.mul_of_nonneg g (taylorMajorant_nonneg F R pos) (taylorMajorant_nonneg G R pos)
  have dSumm : Summable D := summable_sum_mul_antidiagonal_of_summable_mul prodSumm
  have le (m) : taylorMajorant (F*G) R m ≤ D m := by
    rw [taylorMajorant,MvPowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (prod_nonneg fun i _ => pow_nonneg (pos i) _)).trans_eq ?_
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [show m = a.1+a.2 from (mem_antidiagonal.mp ha).symm,norm_mul,taylorPowers_add]
    simp only [taylorMajorant]
    ring
  have summ := Summable.of_nonneg_of_le (taylorMajorant_nonneg (F*G) R pos) le dSumm
  refine ⟨summ,(summ.tsum_le_tsum le dSumm).trans_eq
    (f.tsum_mul_tsum_eq_tsum_sum_antidiagonal g prodSumm).symm,fun z box => ?_⟩
  have abs (P) (h : Summable (taylorMajorant P R)) : Summable (fun m => ‖taylorTerm P z m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_taylorTerm_le P R z box) h
  have eqn (m : σ →₀ ℕ) : taylorTerm (F*G) z m =
      ∑ b ∈ antidiagonal m, taylorTerm F z b.1*taylorTerm G z b.2 := by
    rw [taylorTerm,MvPowerSeries.coeff_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [show m = a.1+a.2 from (mem_antidiagonal.mp ha).symm,taylorPowers_add]
    simp only [taylorTerm]
    ring
  simp_rw [eqn]
  exact ((abs F f).of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal (abs G g).of_norm
    (summable_mul_of_summable_norm (abs F f) (abs G g))).symm

/-- Substituting convergent coordinate series of uniformly bounded mass
into a fixed polynomial gives the same actual value with a uniform mass bound. -/
theorem taylorSeriesPolynomial {σ ι : Type*} [Fintype σ] (P : MvPolynomial ι ℂ)
    (R : σ → ℝ) (pos : ∀ v, 0 ≤ R v) (K : ℝ) (hK : 0 ≤ K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ G : ι → MvPowerSeries σ ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ K) →
      let F := MvPolynomial.eval₂ MvPowerSeries.C G P
      Summable (taylorMajorant F R) ∧ (∑' m, taylorMajorant F R m) ≤ H ∧
      ∀ z : σ → ℂ, (∀ v, ‖z v‖ ≤ R v) →
        (∑' m, taylorTerm F z m) = MvPolynomial.eval (fun j => ∑' m, taylorTerm (G j) z m) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖c‖,norm_nonneg _,fun G _ => ?_⟩
    have h := taylorSeriesMonomial (0 : σ →₀ ℕ) c R
    simp only [MvPolynomial.eval₂_C,MvPolynomial.eval_C]
    refine ⟨h.1,?_,fun z _ => ?_⟩
    · simpa only [MvPowerSeries.monomial_zero_eq_C_apply,Finsupp.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
        using h.2.1.le
    · simpa only [MvPowerSeries.monomial_zero_eq_C_apply,Finsupp.zero_apply,pow_zero,Finset.prod_const_one,mul_one]
        using h.2.2 z
  | add P Q hp hq =>
    obtain ⟨a,ha,p⟩ := hp
    obtain ⟨b,hb,q⟩ := hq
    refine ⟨a+b,add_nonneg ha hb,fun G bound => ?_⟩
    obtain ⟨ps,pm,pv⟩ := p G bound
    obtain ⟨qs,qm,qv⟩ := q G bound
    obtain ⟨ss,sm,sv⟩ := taylorSeriesAdd R pos _ _ ps qs
    simp only [MvPolynomial.eval₂_add]
    exact ⟨ss,sm.trans (add_le_add pm qm),fun z hz => by rw [sv z hz,pv z hz,qv z hz,map_add]⟩
  | mul_X P j hp =>
    obtain ⟨a,ha,p⟩ := hp
    refine ⟨a*K,mul_nonneg ha hK,fun G bound => ?_⟩
    obtain ⟨ps,pm,pv⟩ := p G bound
    obtain ⟨qs,qm⟩ := bound j
    obtain ⟨ss,sm,sv⟩ := taylorSeriesMul R pos _ (G j) ps qs
    have nonneg : 0 ≤ ∑' m, taylorMajorant (G j) R m := tsum_nonneg (taylorMajorant_nonneg _ R pos)
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact ⟨ss,sm.trans (mul_le_mul pm qm nonneg ha),fun z hz => by rw [sv z hz,pv z hz,map_mul,MvPolynomial.eval_X]⟩

end
end SquareFreeQuintic
