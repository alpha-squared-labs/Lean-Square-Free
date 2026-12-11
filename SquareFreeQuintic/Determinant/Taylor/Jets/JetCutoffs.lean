/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetSimplex
public import SquareFreeQuintic.Determinant.DeterminantMethod
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
noncomputable section
open scoped Classical

/-- Invert a shifted rank bound at the one-based singular-value indices.
There are only ℓ cutoffs. Their sum has the coefficient 1/(1+1/r) from the
integral of the increasing function x^(1/r), including the first index. -/
theorem finiteJetCutoffs (r : ℕ) (hr : 0 < r) (c W : ℝ) (hc : 0 < c) (hW : 0 ≤ W)
    (R : ℝ → ℕ) (zero : R 0 = 0) (ranks : ∀ Z : ℝ, 1 ≤ Z → (R Z : ℝ) ≤ c*(Z+W)^r)
    (ℓ : ℕ) :
    let q := 1/(r : ℝ)
    ∃ Z : Fin ℓ → ℝ, (∀ k, (Z k=0 ∨ 1 ≤ Z k) ∧ R (Z k) ≤ k.val ∧
        (((k.val+1 : ℕ) : ℝ)/c)^q-(W+2) ≤ Z k) ∧
      (c⁻¹)^q*(ℓ : ℝ)^(q+1)/(q+1)-(ℓ : ℝ)*(W+2) ≤ ∑ k, Z k := by
  intro q
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have qp : 0 < q := one_div_pos.mpr rp
  let t (k : ℕ) := (((k+1 : ℕ) : ℝ)/c)^q
  let Z (k : Fin ℓ) := if W+2 ≤ t k.val then t k.val-W-1 else 0
  have spec (k : Fin ℓ) : (Z k=0 ∨ 1 ≤ Z k) ∧ R (Z k) ≤ k.val ∧ t k.val-(W+2) ≤ Z k := by
    dsimp only [Z]
    split_ifs with large
    · have hz : 1 ≤ t k.val-W-1 := by linarith
      have tt : (t k.val)^r = ((k.val+1 : ℕ) : ℝ)/c := by
        dsimp [t,q]
        rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
        simp [rp.ne']
      have less : (t k.val-W-1+W)^r < (t k.val)^r :=
        pow_lt_pow_left₀ (by linarith) (by linarith) hr.ne'
      have rank := (ranks _ hz).trans_lt (mul_lt_mul_of_pos_left less hc)
      rw [tt,mul_div_cancel₀ _ hc.ne'] at rank
      refine ⟨Or.inr hz,?_,by linarith⟩
      exact Nat.le_of_lt_succ (by exact_mod_cast rank)
    · exact ⟨Or.inl rfl,zero ▸ Nat.zero_le _,by linarith [lt_of_not_ge large]⟩
  refine ⟨Z,spec,?_⟩
  have mono : MonotoneOn (fun x : ℝ => x^q) (Set.Icc 0 (0+(ℓ : ℝ))) :=
    fun x hx y _ xy => Real.rpow_le_rpow hx.1 xy qp.le
  have integ := mono.integral_le_sum
  simp only [zero_add] at integ
  rw [integral_rpow (Or.inl (by linarith)),Real.zero_rpow (by linarith),sub_zero] at integ
  have scale (k : ℕ) : t k = (c⁻¹)^q*((k+1 : ℕ):ℝ)^q := by
    dsimp [t]; rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity),mul_comm]
  have lower := mul_le_mul_of_nonneg_left integ (Real.rpow_nonneg (inv_nonneg.mpr hc.le) q)
  rw [mul_sum] at lower
  simp_rw [← scale] at lower
  have ss := sum_le_sum (s := (univ : Finset (Fin ℓ))) fun k _ => (spec k).2.2
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fin.sum_univ_eq_sum_range] at ss
  rw [← mul_div_assoc] at lower
  linarith

/-- Both actual jet-rank functions satisfy the input to cutoff inversion.
The bound for a relation is uniform over choices of its initial monomial. -/
theorem weightedCutoffRanks {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ) :
    let n := Fintype.card σ
    let r := n-1
    let W := ∑ i, w i
    let P := ∏ i, w i
    let free := fun Z => (jetExponents w Z).card
    let cut := fun (a : σ →₀ ℕ) Z => free Z-free (Z-Finsupp.weight w a)
    (free 0 = 0 ∧ ∀ Z : ℝ, 1 ≤ Z → (free Z : ℝ) ≤ (1/((n.factorial:ℝ)*P))*(Z+W)^n) ∧
    ∀ a, Finsupp.weight w a ≤ D → cut a 0 = 0 ∧ ∀ Z : ℝ, 1 ≤ Z →
      (cut a Z : ℝ) ≤ (D/((r.factorial:ℝ)*P))*(Z+W)^r := by
  intro n r W P free cut
  have empty : jetExponents w 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have lt := (memJetExponents hw _).mp hm
    rw [Finsupp.weight_eq_sum] at lt
    exact lt.not_ge (sum_nonneg fun i _ => nsmul_nonneg (hw i).le _)
  have zero : free 0 = 0 := by simp [free,empty]
  refine ⟨⟨zero,fun Z hZ => ?_⟩,fun a ha => ⟨by simp [cut,zero],fun Z hZ => ?_⟩⟩
  · simpa [n,P,W,free,div_eq_mul_inv,mul_comm] using (jetSimplexCount w hw Z hZ).2
  · have pos : 0 < (r.factorial:ℝ)*P := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i)
    have nn : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
    apply (jetRankDifference w hw a Z hZ).trans
    change Finsupp.weight w a*(Z+W)^r/((r.factorial:ℝ)*P) ≤ _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith) _)) pos.le

/-- Once these finitely many cutoff levels have been chosen, entrywise
approximations on their common neighborhood suffice for the stated
determinant saving. Neither their constants nor their neighborhoods need
to have been fixed simultaneously in advance. -/
theorem jetDeterminantSaving (r : ℕ) (hr : 0 < r) (c W : ℝ) (hc : 0 < c) (hW : 0 ≤ W)
    (R : ℝ → ℕ) (zero : R 0 = 0) (ranks : ∀ Z : ℝ, 1 ≤ Z → (R Z : ℝ) ≤ c*(Z+W)^r)
    (ℓ : ℕ) :
    let q := 1/(r : ℝ)
    ∃ Z : Fin ℓ → ℝ, (∀ k, Z k = 0 ∨ 1 ≤ Z k) ∧ ∀ M : ℝ → Matrix (Fin ℓ) (Fin ℓ) ℂ,
      (∀ k, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ,
        B.rank ≤ R (Z k) ∧ ∀ i j, ‖M X i j-B i j‖ ≤ C*X^(-Z k)) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ‖(M X).det‖ ≤
        C*X^(-((c⁻¹)^q*(ℓ : ℝ)^(q+1)/(q+1)-(ℓ : ℝ)*(W+2))) := by
  intro q
  obtain ⟨Z,choice,save⟩ := finiteJetCutoffs r hr c W hc hW R zero ranks ℓ
  refine ⟨Z,fun k => (choice k).1,?_⟩
  intro M approx
  choose C positive near using approx
  obtain ⟨B,pos,event⟩ := realDeterminantBound M Z (by
    refine ⟨1+∑ k, C k,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun k _ => (positive k).le),?_⟩
    filter_upwards [Filter.eventually_all.mpr near,Filter.eventually_ge_atTop (1:ℝ)] with X atX hX k
    obtain ⟨A,rk,err⟩ := atX k
    refine ⟨A,rk.trans (choice k).2.1,fun i j => (err i j).trans ?_⟩
    have le := single_le_sum (fun j _ => (positive j).le) (mem_univ k)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hX) _))
  refine ⟨B,pos,?_⟩
  filter_upwards [event,Filter.eventually_ge_atTop (1:ℝ)] with X h hX
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg save)) pos.le)

end
end SquareFreeQuintic
