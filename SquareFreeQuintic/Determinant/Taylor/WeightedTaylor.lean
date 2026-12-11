/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.WeightedJet
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace SquareFreeQuintic
open Finset Finsupp
noncomputable section
open scoped Classical

/-- Coefficient mass at the fixed polyradius before the box is shrunk. -/
def taylorMajorant {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℂ) (R : σ → ℝ) (m : σ →₀ ℕ) : ℝ :=
  ‖F.coeff m‖ * ∏ i, R i ^ (m i)

def taylorTerm {σ : Type*} [Fintype σ] (F : MvPowerSeries σ ℂ) (z : σ → ℂ) (m : σ →₀ ℕ) : ℂ :=
  F.coeff m * ∏ i, z i ^ (m i)

/-- If the absolute coefficient mass at a fixed polyradius is at most H,
the strict weighted truncation has error at most H times X^(-Z) throughout
the shrinking box. The bound is uniform in all series with this mass bound. -/
theorem weightedTaylorRemainder {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (F : MvPowerSeries σ ℂ) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (H : ℝ)
    (summable : Summable (taylorMajorant F R)) (mass : (∑' m, taylorMajorant F R m) ≤ H)
    (X Z : ℝ) (hX : 1 ≤ X) (z : σ → ℂ) (box : ∀ i, ‖z i‖ ≤ R i*X^(-w i)) :
    Summable (taylorTerm F z) ∧
      ‖(∑' m, taylorTerm F z m) - ∑ m ∈ jetExponents w Z, taylorTerm F z m‖ ≤ H*X^(-Z) := by
  let S := jetExponents w Z
  let major := taylorMajorant F R
  have xpos := zero_lt_one.trans_le hX
  have nn (m) : 0 ≤ major m := mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => pow_nonneg (pos i) _)
  have scaled (m : σ →₀ ℕ) : ‖taylorTerm F z m‖ ≤ major m * X^(-weight w m) := by
    have wsum : -weight w m = ∑ i, (-w i)*(m i : ℝ) := by
      rw [weight_eq_sum,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [nsmul_eq_mul]; ring
    simp only [taylorTerm,norm_mul,norm_prod,norm_pow]
    calc
      _ ≤ ‖F.coeff m‖ * ∏ i, (R i*X^(-w i))^(m i) := by
        gcongr with i
        exact box i
      _ = _ := by
        simp only [major,taylorMajorant,mul_pow,prod_mul_distrib,wsum,Real.rpow_sum_of_pos xpos,
          Real.rpow_mul_natCast xpos.le]
        ring
  have ns : Summable fun m => ‖taylorTerm F z m‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable
    intro m
    have wt : 0 ≤ weight w m := by rw [weight_eq_sum]; exact sum_nonneg fun i _ => nsmul_nonneg (hw i).le _
    exact (scaled m).trans (mul_le_of_le_one_right (nn m) (Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr wt)))
  refine ⟨ns.of_norm,?_⟩
  rw [← ns.of_norm.sum_add_tsum_subtype_compl S,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (ns.subtype _)).trans
  have major_sum := summable.subtype (fun m => m ∉ S)
  have le := (ns.subtype (fun m => m ∉ S)).tsum_le_tsum (g := fun (m : {m // m ∉ S}) => major m.val*X^(-Z)) (fun m => by
    apply (scaled m.val).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg
      (le_of_not_gt fun h => m.property ((memJetExponents hw _).mpr h)))) (nn _)) (major_sum.mul_right _)
  rw [tsum_mul_right] at le
  apply le.trans (mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg xpos.le _))
  have total := summable.sum_add_tsum_subtype_compl S
  have finite : 0 ≤ ∑ m ∈ S, major m := sum_nonneg fun m _ => nn m
  change (∑' m : {m // m ∉ S}, major m.val) ≤ H
  change (∑ m ∈ S, major m) + (∑' m : {m // m ∉ S}, major m.val) = _ at total
  linarith

/-- For a nonzero constant limiting jet the shrinking boxes are eventually
free of zeros. The same threshold works throughout a neighborhood with the
given constant-coefficient lower bound and coefficient-mass upper bound. -/
theorem weightedConstantExcludesZeros {σ : Type*} [Fintype σ] (w : σ → ℝ) (d : ℝ) (hd : 0 < d)
    (lower : ∀ i, d ≤ w i) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (H c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ F : MvPowerSeries σ ℂ, c ≤ ‖F.coeff 0‖ →
      Summable (taylorMajorant F R) → (∑' m, taylorMajorant F R m) ≤ H →
      ∀ z : σ → ℂ, (∀ i, ‖z i‖ ≤ R i*X^(-w i)) → (∑' m, taylorTerm F z m) ≠ 0 := by
  have hw (i) : 0 < w i := hd.trans_le (lower i)
  have single : jetExponents w d = {0} := by
    ext m
    rw [memJetExponents hw,mem_singleton]
    constructor
    · intro lt
      by_contra nz
      obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp nz
      have one : (1:ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      rw [weight_eq_sum] at lt
      have le := single_le_sum (s := univ) (f := fun j => m j • w j)
        (fun j _ => nsmul_nonneg (hw j).le _) (mem_univ i)
      rw [nsmul_eq_mul] at le
      nlinarith [lower i,mul_le_mul_of_nonneg_right one (hw i).le]
    · rintro rfl; simpa using hd
  have decay : Filter.Tendsto (fun X : ℝ => H*X^(-d)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop hd).const_mul H
  filter_upwards [decay.eventually_lt_const hc,Filter.eventually_ge_atTop (1:ℝ)] with X small hX
  intro F constant summable mass z box zero
  have h := (weightedTaylorRemainder w hw F R pos H summable mass X d hX z box).2
  rw [zero] at h
  have coefficient : ‖F.coeff 0‖ ≤ H*X^(-d) := by simpa [single,taylorTerm] using h
  exact (constant.trans coefficient).not_gt small

private theorem shift_truncated {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (F : MvPowerSeries σ ℂ) (Z : ℝ) (z : σ → ℂ) (a : σ →₀ ℕ) :
    (∑ b ∈ jetExponents w Z, taylorTerm (F*MvPowerSeries.monomial a 1) z b) =
      (∏ i, z i^(a i)) * ∑ b ∈ jetExponents w (Z-weight w a), taylorTerm F z b := by
  classical
  let S := jetExponents w Z
  let T := jetExponents w (Z-weight w a)
  have shift : S.filter (fun b => a ≤ b) = T.image (fun b => b+a) := by
    ext b
    constructor
    · intro h
      obtain ⟨hb,le⟩ := mem_filter.mp h
      have hba := tsub_add_cancel_of_le le
      refine mem_image.mpr ⟨b-a,(memJetExponents hw _).mpr ?_,hba⟩
      have wt := (memJetExponents hw _).mp hb
      have eqn : weight w (b-a)+weight w a=weight w b := by rw [← map_add,hba]
      linarith
    · intro h
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      have wtc := (memJetExponents hw _).mp hc
      exact mem_filter.mpr ⟨(memJetExponents hw _).mpr (by rw [map_add]; linarith),by simp⟩
  change (∑ b ∈ S, _) = _ * ∑ b ∈ T, _
  rw [← sum_filter_of_ne (p := fun b => a ≤ b) (by
    intro b _ hn
    by_contra le
    exact hn (by simp [taylorTerm,MvPowerSeries.coeff_mul_monomial,le])),shift,
    sum_image (fun _ _ _ _ eqn => add_right_cancel eqn),Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [taylorTerm,MvPowerSeries.coeff_mul_monomial,le_add_self,ite_true,add_tsub_cancel_right,mul_one,
    Finsupp.add_apply,pow_add,prod_mul_distrib]
  ring

/-- At a zero of the full relation, evaluating the truncated product by any
monomial has the same weight-Z saving. Its constant includes the original
polyradius to the power of that monomial. -/
theorem weightedRelationRemainder {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (F : MvPowerSeries σ ℂ) (R : σ → ℝ) (pos : ∀ i, 0 ≤ R i) (H : ℝ)
    (summable : Summable (taylorMajorant F R)) (mass : (∑' m, taylorMajorant F R m) ≤ H)
    (X Z : ℝ) (hX : 1 ≤ X) (z : σ → ℂ) (box : ∀ i, ‖z i‖ ≤ R i*X^(-w i))
    (root : (∑' m, taylorTerm F z m) = 0) (a : σ →₀ ℕ) :
    ‖∑ b ∈ jetExponents w Z, taylorTerm (F*MvPowerSeries.monomial a 1) z b‖ ≤
      (∏ i, R i^(a i))*H*X^(-Z) := by
  have xpos := zero_lt_one.trans_le hX
  have err := (weightedTaylorRemainder w hw F R pos H summable mass X (Z-weight w a) hX z box).2
  rw [root,zero_sub,norm_neg] at err
  have wt : -weight w a = ∑ i, (-w i)*(a i : ℝ) := by
    rw [weight_eq_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [nsmul_eq_mul]; ring
  have mon : ‖∏ i, z i^(a i)‖ ≤ (∏ i, R i^(a i))*X^(-weight w a) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (R i*X^(-w i))^(a i) := by simp only [norm_pow]; gcongr with i; exact box i
      _ = _ := by simp only [mul_pow,prod_mul_distrib,wt,Real.rpow_sum_of_pos xpos,Real.rpow_mul_natCast xpos.le]
  rw [shift_truncated w hw,norm_mul]
  apply (mul_le_mul mon err (norm_nonneg _) (mul_nonneg (prod_nonneg fun i _ => pow_nonneg (pos i) _) (Real.rpow_nonneg xpos.le _))).trans_eq
  rw [mul_mul_mul_comm,← Real.rpow_add xpos]
  congr 2
  ring

end
end SquareFreeQuintic
