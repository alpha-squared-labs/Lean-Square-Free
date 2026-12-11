/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TaylorSeriesOperations
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetFamily
import Mathlib.Analysis.Analytic.Binomial

/-! A single coordinate factor of the analytic chart above the cofactor base. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Finsupp
open scoped Classical NNReal ENNReal
noncomputable section

/-- The binomial expansion of `(1+b*zᵢ)^a` in the single coordinate `i`. -/
def taylorOnePlusCpow {σ : Type*} (i : σ) (a b : ℂ) : MvPowerSeries σ ℂ :=
  jetSeries fun m =>
    if m = single i (m i) then Ring.choose a (m i)*b^(m i) else 0

/-- A bound for the radius-half univariate series bounds every coordinate
factor whenever the rescaled coordinate stays in that disk. -/
theorem taylorBinomialFactor {σ : Type*} [Fintype σ] (a : ℂ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (i : σ) (b : ℂ) (R : σ → ℝ), (∀ v, 0 ≤ R v) → ‖b‖*R i ≤ 1/2 →
      let F := taylorOnePlusCpow i a b
      Summable (taylorMajorant F R) ∧ (∑' m, taylorMajorant F R m) ≤ H ∧
      ∀ z : σ → ℂ, (∀ v, ‖z v‖ ≤ R v) → (∑' m, taylorTerm F z m) = (1+b*z i)^a := by
  classical
  let U (n : ℕ) := ‖Ring.choose a n‖*(1/2:ℝ)^n
  have major : Summable U := by
    have half : ((1/2 : ℝ≥0) : ℝ≥0∞) < 1 := by norm_num
    have cast_half : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num [NNReal.coe_div]
    have hs := (binomialSeries ℂ a).summable_norm_mul_pow (half.trans_le (binomialSeries_radius_ge_one (a := a)))
    simpa only [U,binomialSeries,FormalMultilinearSeries.ofScalars_norm,cast_half] using hs
  refine ⟨∑' n, U n,tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (by positivity)),?_⟩
  intro i b R pos small F
  let e : ℕ → (σ →₀ ℕ) := single i
  have inj : Function.Injective e := fun n m h => by simpa [e] using congrArg (fun v : σ →₀ ℕ => v i) h
  have outside (m) (hm : m ∉ Set.range e) : F.coeff m = 0 := by
    have ne : m ≠ single i (m i) := fun h => hm ⟨m i,h.symm⟩
    change (if m = single i (m i) then Ring.choose a (m i)*b^(m i) else 0) = 0
    exact ite_eq_right ne
  have coeff (n) : F.coeff (e n) = Ring.choose a n*b^n := by
    change (if e n = single i ((e n) i) then Ring.choose a ((e n) i)*b^((e n) i) else 0) = _
    simp [e]
  have mono {A : Type} [CommMonoid A] (z : σ → A) (n : ℕ) : (∏ j, z j^((e n) j)) = z i^n := by
    rw [Finset.prod_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [e,single_eq_of_ne hj])]
    simp [e]
  have showMajor (n : ℕ) : taylorMajorant F R (e n) = ‖Ring.choose a n‖*(‖b‖*R i)^n := by
    rw [taylorMajorant,coeff,mono R n,norm_mul,norm_pow,mul_pow,mul_assoc]
  have le (n : ℕ) : (taylorMajorant F R ∘ e) n ≤ U n := by
    simp only [Function.comp_apply,showMajor,U]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pos i)) small _) (norm_nonneg _)
  have compSumm : Summable (taylorMajorant F R ∘ e) := Summable.of_nonneg_of_le
    (fun n => by rw [Function.comp_apply,showMajor]; positivity [pos i]) le major
  have sumMajor := (inj.hasSum_iff (f := taylorMajorant F R) (fun m hm => by
    rw [taylorMajorant,outside m hm,norm_zero,zero_mul])).mp compSumm.hasSum
  refine ⟨sumMajor.summable,sumMajor.tsum_eq.trans_le (compSumm.tsum_le_tsum le major),fun z box => ?_⟩
  have disk : b*z i ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal,Metric.mem_ball,dist_zero_right,norm_mul]
    exact ((mul_le_mul_of_nonneg_left (box i) (norm_nonneg _)).trans small).trans_lt (by norm_num)
  have univSum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub disk
  have compSum : HasSum (taylorTerm F z ∘ e) ((1+b*z i)^a) := by
    apply univSum.congr_fun
    intro n
    simp only [sub_zero,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,
      Function.comp_apply,taylorTerm,coeff,mono z n,mul_pow,mul_assoc]
  exact ((inj.hasSum_iff (f := taylorTerm F z) (fun m hm => by rw [taylorTerm,outside m hm,zero_mul])).mp compSum).tsum_eq

end
end SquareFreeQuintic
