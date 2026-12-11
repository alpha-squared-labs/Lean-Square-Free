/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Polynomial.Basic
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! The top-degree cells in a bigraded standard-monomial count give
nonnegative integral mixed degrees in every positive direction. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Polynomial Finset
open scoped Topology
noncomputable section

private def binomialRay (p u A : ℕ) : ℚ[X] :=
  (preHilbertPoly ℚ p u).comp (C (A : ℚ) * X)

private theorem binomialRay_eval (p u A k : ℕ) (hu : u ≤ A*k) :
    (binomialRay p u A).eval (k:ℚ) = (A*k-u+p).choose p := by
  rw [binomialRay,eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,
    preHilbertPoly_eq_choose_add_sub _ _ (by omega : u ≤ A*k+p),
    show A*k+p-u = A*k-u+p by omega]

private theorem binomialRay_degree (p u A : ℕ) (ha : 0 < A) :
    (binomialRay p u A).natDegree = p := by
  rw [binomialRay,natDegree_comp,natDegree_preHilbertPoly,natDegree_C_mul_X _ (by positivity),mul_one]

private theorem binomialRay_lead (p u A : ℕ) (ha : 0 < A) :
    (binomialRay p u A).leadingCoeff = (p.factorial:ℚ)⁻¹ * (A:ℚ)^p := by
  have deg := natDegree_C_mul_X (A:ℚ) (by positivity)
  rw [binomialRay,leadingCoeff_comp (by omega : (C (A:ℚ)*X).natDegree ≠ 0),
    leadingCoeff_preHilbertPoly,natDegree_preHilbertPoly,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]

private def cellRay (p q u v A B : ℕ) : ℚ[X] := binomialRay p u A * binomialRay q v B

private theorem cellRay_degree (p q u v A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    (cellRay p q u v A B).natDegree = p+q := by
  have nz (p u A : ℕ) (h : 0 < A) : binomialRay p u A ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [binomialRay_lead _ _ _ h]
    positivity
  rw [cellRay,natDegree_mul (nz _ _ _ ha) (nz _ _ _ hb),
    binomialRay_degree _ _ _ ha,binomialRay_degree _ _ _ hb]

private theorem cellRay_eventually (p q u v A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, (cellRay p q u v A B).eval (k:ℚ) =
      ((A*k-u+p).choose p * (B*k-v+q).choose q : ℕ) := by
  filter_upwards [eventually_ge_atTop (max u v)] with k hk
  rw [cellRay,eval_mul,binomialRay_eval _ _ _ _ ((le_max_left _ _).trans (hk.trans (Nat.le_mul_of_pos_left _ ha))),
    binomialRay_eval _ _ _ _ ((le_max_right _ _).trans (hk.trans (Nat.le_mul_of_pos_left _ hb))),Nat.cast_mul]

private theorem polynomial_coefficient_limit (P : ℚ[X]) (r : ℕ) (hd : P.natDegree ≤ r) :
    Tendsto (fun k : ℕ => P.eval (k:ℚ)/(k:ℚ)^r) atTop (𝓝 (P.coeff r)) := by
  rcases eq_or_ne P 0 with rfl|hn
  · simp
  rcases hd.eq_or_lt with he|hl
  · have deg : P.degree = ((X:ℚ[X])^r).degree := by simp [degree_eq_natDegree hn,he]
    simpa [Function.comp_def,← he,coeff_natDegree] using
      ((div_tendsto_atTop_leadingCoeff_div_of_degree_eq deg).comp
        (tendsto_natCast_atTop_atTop (R := ℚ)))
  · have deg : P.degree < ((X:ℚ[X])^r).degree := degree_lt_degree (by simpa using hl)
    simpa [Function.comp_def,coeff_eq_zero_of_natDegree_lt hl] using
      ((div_tendsto_atTop_zero_of_degree_lt deg).comp (tendsto_natCast_atTop_atTop (R := ℚ)))

/-- Eventual Hilbert bounds with the same coefficient of the maximal allowed
degree determine that coefficient in the intervening polynomial. -/
theorem hilbertPolynomialSqueeze (L P U : ℚ[X]) (s : ℕ)
    (ld : L.natDegree ≤ s) (ud : U.natDegree ≤ s) (same : L.coeff s = U.coeff s)
    (bounds : ∀ᶠ k : ℕ in atTop, 0 ≤ P.eval (k:ℚ) ∧
      L.eval (k:ℚ) ≤ P.eval (k:ℚ) ∧ P.eval (k:ℚ) ≤ U.eval (k:ℚ)) :
    P.natDegree ≤ s ∧ P.coeff s = L.coeff s := by
  have pd := (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds P U
    (bounds.mono (fun _ h => h.1)) (bounds.mono (fun _ h => h.2.2))).trans ud
  have lo := le_of_tendsto_of_tendsto (polynomial_coefficient_limit L s ld)
    (polynomial_coefficient_limit P s pd) (bounds.mono (fun k h => by
      exact div_le_div_of_nonneg_right h.2.1 (by positivity)))
  have hi := le_of_tendsto_of_tendsto (polynomial_coefficient_limit P s pd)
    (polynomial_coefficient_limit U s ud) (bounds.mono (fun k h => by
      exact div_le_div_of_nonneg_right h.2.2 (by positivity)))
  exact ⟨pd,le_antisymm (hi.trans_eq same.symm) lo⟩

private theorem cell_coefficient (p q u v A B r : ℕ) (ha : 0 < A) (hb : 0 < B) (bound : p+q ≤ r) :
    (r.factorial:ℚ)*(cellRay p q u v A B).coeff r =
      if p+q = r then ((r.choose q:ℕ):ℚ)*(A:ℚ)^(r-q)*(B:ℚ)^q else 0 := by
  rcases bound.eq_or_lt with rfl|hl
  · simp only [ite_true,Nat.add_sub_cancel_right]
    have coeff := (cellRay p q u v A B).coeff_natDegree
    rw [cellRay_degree _ _ _ _ _ _ ha hb] at coeff
    rw [coeff,cellRay,leadingCoeff_mul,
      binomialRay_lead _ _ _ ha,binomialRay_lead _ _ _ hb]
    have fac : (((p+q).choose q:ℕ):ℚ) * p.factorial * q.factorial = (p+q).factorial := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
    rw [← fac]
    field_simp
  · simp [hl.ne,coeff_eq_zero_of_natDegree_lt ((cellRay_degree _ _ _ _ _ _ ha hb).trans_lt hl)]

private theorem polynomial_remainder_bound (P : ℝ[X]) (r : ℕ) (hd : P.natDegree ≤ r) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k : ℕ in atTop,
      |P.eval (k:ℝ)-P.coeff r*(k:ℝ)^r| ≤ C₀*((k:ℝ)^r/k) := by
  let E := P - C (P.coeff r)*X^r
  have low : ∀ m, r ≤ m → E.coeff m = 0 := by
    intro m hm
    rcases hm.eq_or_lt with rfl|hl
    · simp [E]
    · simp [E,hl.ne',coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)]
  have bound : (E*X).degree ≤ ((X:ℝ[X])^r).degree := by
    rw [degree_X_pow,degree_le_iff_coeff_zero]
    intro n hn
    have lt : r < n := by exact_mod_cast hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (coeff_mul_X E m).trans (low m (by omega))
  obtain ⟨C₀,hpos,hO⟩ := ((E*X).isBigO_atTop_of_degree_le _ bound).exists_pos
  refine ⟨C₀,hpos,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hO.bound,eventually_gt_atTop (0:ℕ)] with k hk hp
  have kp : 0 < (k:ℝ) := by positivity
  simp only [Real.norm_eq_abs,eval_mul,eval_X,eval_pow,abs_mul,
    abs_of_nonneg kp.le,abs_pow] at hk
  simpa [E,mul_div_assoc] using (le_div_iff₀ kp).mpr hk

/-- A single set of top-degree cells supplies all the mixed multiplicities.
The eventual diagonal polynomial fixes the degree and gives positivity. -/
theorem hilbertCellMixedLimits (H : ℕ → ℕ → ℕ) (M N r : ℕ) (p q u v : Fin N → ℕ)
    (cells : ∀ a b, M < a → M < b →
      H a b = ∑ i, (a-u i+p i).choose (p i)*(b-v i+q i).choose (q i))
    (P : ℚ[X]) (degree : P.natDegree = r) (pos : 0 < P.leadingCoeff)
    (diag : ∀ᶠ k : ℕ in atTop, (H k k : ℚ) = P.eval (k:ℚ)) :
    ∃ d : ℕ → ℕ,
      (∀ A B : ℕ, 0 < A → 0 < B →
        Tendsto (fun k : ℕ => (r.factorial:ℝ)*H (A*k) (B*k)/(k:ℝ)^r)
          atTop (𝓝 (∑ j ∈ range (r+1), (r.choose j:ℝ)*d j*(A:ℝ)^(r-j)*(B:ℝ)^j)) ∧
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k : ℕ in atTop,
          |(H (A*k) (B*k):ℝ) -
            ((∑ j ∈ range (r+1), (r.choose j:ℝ)*d j*(A:ℝ)^(r-j)*(B:ℝ)^j)/r.factorial)*(k:ℝ)^r| ≤
            C₀*((k:ℝ)^r/k)) ∧
      0 < ∑ j ∈ range (r+1), (r.choose j:ℝ)*d j*(1:ℝ)^(r-j)*(1:ℝ)^j := by
  classical
  let S (A B : ℕ) (i : Fin N) := cellRay (p i) (q i) (u i) (v i) A B
  have values (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
      ∀ᶠ k : ℕ in atTop, (H (A*k) (B*k):ℚ) = ∑ i, (S A B i).eval (k:ℚ) := by
    have all := eventually_all.mpr (fun i : Fin N => cellRay_eventually (p i) (q i) (u i) (v i) A B ha hb)
    filter_upwards [all,eventually_gt_atTop M] with k hk hm
    rw [cells _ _ (hm.trans_le (Nat.le_mul_of_pos_left _ ha)) (hm.trans_le (Nat.le_mul_of_pos_left _ hb)),Nat.cast_sum]
    exact sum_congr rfl (fun i _ => (hk i).symm)
  have bound (i : Fin N) : p i + q i ≤ r := by
    have nonneg (j : Fin N) : ∀ᶠ k : ℕ in atTop, 0 ≤ (S 1 1 j).eval (k:ℚ) := by
      filter_upwards [cellRay_eventually (p j) (q j) (u j) (v j) 1 1 one_pos one_pos] with k hk
      rw [show (S 1 1 j).eval (k:ℚ) = _ from hk]; positivity
    have major : ∀ᶠ k : ℕ in atTop, (S 1 1 i).eval (k:ℚ) ≤ P.eval (k:ℚ) := by
      filter_upwards [values 1 1 one_pos one_pos,diag,eventually_all.mpr nonneg] with k hv hp hpos
      simp only [one_mul] at hv
      rw [← hp,hv]
      exact single_le_sum (fun j _ => hpos j) (mem_univ i)
    exact (cellRay_degree _ _ _ _ 1 1 one_pos one_pos).symm.trans_le
      ((OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ (nonneg i) major).trans_eq degree)
  let T := univ.filter (fun i => p i+q i = r)
  let d (j : ℕ) := (T.filter (fun i => q i = j)).card
  have maps (i : Fin N) (hi : i ∈ T) : q i ∈ range (r+1) := by
    have eqn := (mem_filter.mp hi).2
    simp only [mem_range]; omega
  have topCoeff (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
      (r.factorial:ℚ)*(∑ i, S A B i).coeff r =
        ∑ j ∈ range (r+1), (r.choose j:ℚ)*d j*(A:ℚ)^(r-j)*(B:ℚ)^j := by
    let W (j : ℕ) := (r.choose j:ℚ)*(A:ℚ)^(r-j)*(B:ℚ)^j
    have eqn : (∑ i, (r.factorial:ℚ)*(S A B i).coeff r) =
        ∑ j ∈ range (r+1), (r.choose j:ℚ)*d j*(A:ℚ)^(r-j)*(B:ℚ)^j := by
      calc
        _ = ∑ i ∈ T, W (q i) := by
          rw [sum_filter]
          exact sum_congr rfl (fun i _ => cell_coefficient _ _ _ _ A B r ha hb (bound i))
        _ = ∑ j ∈ range (r+1), ∑ i ∈ T with q i = j, W j := (sum_fiberwise_of_maps_to' maps W).symm
        _ = _ := by apply sum_congr rfl; intro j _; simp [d,W]; ring
    simpa only [finsetSum_coeff,mul_sum] using eqn
  have rayDegree (A B : ℕ) (ha : 0 < A) (hb : 0 < B) : (∑ i, S A B i).natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (cellRay_degree _ _ _ _ _ _ ha hb).trans_le (bound i))
  have ray (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
      Tendsto (fun k : ℕ => (r.factorial:ℚ)*H (A*k) (B*k)/(k:ℚ)^r) atTop
        (𝓝 (∑ j ∈ range (r+1), (r.choose j:ℚ)*d j*(A:ℚ)^(r-j)*(B:ℚ)^j)) := by
    rw [← topCoeff A B ha hb]
    apply ((polynomial_coefficient_limit _ r (rayDegree A B ha hb)).const_mul (r.factorial:ℚ)).congr'
    filter_upwards [values A B ha hb] with k hk
    simp [hk,mul_div_assoc,eval_finsetSum]
  have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
  refine ⟨d,fun A B ha hb => ?_,?_⟩
  · refine ⟨by simpa [Function.comp_def] using (cont.continuousAt.tendsto.comp (ray A B ha hb)),?_⟩
    let Q := (∑ i, S A B i).map (Rat.castHom ℝ)
    obtain ⟨C₀,cp,hbound⟩ := polynomial_remainder_bound Q r (by
      dsimp only [Q]
      rw [natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
      exact rayDegree A B ha hb)
    refine ⟨C₀,cp,?_⟩
    have leading : Q.coeff r =
        (∑ j ∈ range (r+1), (r.choose j:ℝ)*d j*(A:ℝ)^(r-j)*(B:ℝ)^j)/r.factorial := by
      apply (eq_div_iff (by positivity)).mpr
      dsimp only [Q]
      rw [mul_comm,coeff_map]
      simpa only [map_mul,map_natCast,map_sum,map_pow] using congrArg (Rat.castHom ℝ) (topCoeff A B ha hb)
    filter_upwards [values A B ha hb,hbound] with k hv hk
    have val : Q.eval (k:ℝ) = (H (A*k) (B*k):ℝ) := by
      have e := congrArg (fun z : ℚ => (z:ℝ)) hv.symm
      simpa [Q,eval_map,← eval_finsetSum] using e
    rwa [← leading,← val]
  · have fromP := (polynomial_coefficient_limit P r degree.le).const_mul (r.factorial:ℚ)
    have positiveLimit : Tendsto (fun k : ℕ => (r.factorial:ℚ)*H k k/(k:ℚ)^r)
        atTop (𝓝 ((r.factorial:ℚ)*P.leadingCoeff)) := by
      rw [← coeff_natDegree,degree]
      apply fromP.congr'
      filter_upwards [diag] with k hk
      rw [hk,mul_div_assoc]
    have same := tendsto_nhds_unique (by simpa only [one_mul] using ray 1 1 one_pos one_pos) positiveLimit
    have hp : (0:ℚ) < ∑ j ∈ range (r+1), (r.choose j:ℚ)*d j*(1:ℚ)^(r-j)*(1:ℚ)^j := by
      simpa using (same.trans_gt (by positivity))
    exact_mod_cast hp

end
end SquareFreeQuintic
