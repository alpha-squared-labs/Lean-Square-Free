/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate
public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate

/-! The physical blocks in descending dimension order and their exponent sum. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- The physical block at step `i` pays the new part of the cumulative
threshold in dimension `5-i`. -/
def windowPrimeWidth (ρ : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  let k := i.rev
  cumulativeExponent ρ k - (if h : k.val+1 < 5 then cumulativeExponent ρ ⟨k.val+1,h⟩ else 0)

/-- The cumulative threshold dominates the requested exponent. It is
antitone in the dimension index used by the window certificate. -/
theorem windowCumulativeExponent (ρ : Fin 5 → ℝ) :
    (∀ i, ρ i ≤ cumulativeExponent ρ i) ∧ Antitone (cumulativeExponent ρ) := by
  refine ⟨fun i => le_sup' ρ (mem_Ici.mpr le_rfl),?_⟩
  intro i j le
  apply sup'_le
  intro k hk
  exact le_sup' ρ (mem_Ici.mpr (le.trans (mem_Ici.mp hk)))

/-- The stage widths are nonnegative and sum to the top cumulative exponent. Their partial
sums recover the cumulative exponents, whose sum equals the dimension-weighted width sum. -/
theorem windowPrimeWidths (ρ : Fin 5 → ℝ) (last : 0 ≤ ρ 4) (top : cumulativeExponent ρ 0 ≤ 1) :
    (∀ i, 0 ≤ windowPrimeWidth ρ i ∧ windowPrimeWidth ρ i ≤ 1) ∧
    (∀ i : Fin 5, (∑ k ∈ univ.filter (fun k : Fin 5 => k.val ≤ i.val),windowPrimeWidth ρ k) =
      cumulativeExponent ρ i.rev) ∧
    (∑ k,windowPrimeWidth ρ k) = cumulativeExponent ρ 0 ∧
    (∑ k : Fin 5,(5-(k.val:ℝ))*windowPrimeWidth ρ k) = ∑ k,cumulativeExponent ρ k := by
  let E := cumulativeExponent ρ
  obtain ⟨lower,mono⟩ := windowCumulativeExponent ρ
  have nonneg (k : Fin 5) : 0 ≤ E k :=
    last.trans ((lower 4).trans (mono (Fin.le_last k)))
  have cumulative (i : Fin 5) : (∑ k ∈ univ.filter (fun k : Fin 5 => k.val ≤ i.val),windowPrimeWidth ρ k) = E i.rev := by
    fin_cases i <;> simp [windowPrimeWidth,sum_filter,Fin.sum_univ_succ,Fin.rev,Fin.reduceFinMk,E]
  refine ⟨?_,cumulative,?_,?_⟩
  · intro i
    have cap : E i.rev ≤ 1 := (mono (Fin.zero_le _)).trans top
    unfold windowPrimeWidth
    dsimp only
    split
    · have m := mono (show i.rev ≤ ⟨i.rev.val+1,‹i.rev.val+1<5›⟩ from Nat.le_succ _)
      have p := nonneg ⟨i.rev.val+1,‹i.rev.val+1<5›⟩
      exact ⟨sub_nonneg.mpr m,(sub_le_self _ p).trans cap⟩
    · exact ⟨by simpa using nonneg i.rev,by simpa using cap⟩
  · simpa [E,Fin.rev,filter_true_of_mem (fun k (_ : k ∈ (univ : Finset (Fin 5))) =>
      (show k.val≤4 from Nat.le_of_lt_succ k.isLt))] using cumulative (4:Fin 5)
  · simp [windowPrimeWidth,Fin.sum_univ_succ,Fin.rev,Fin.reduceFinMk]
    ring

/-- The good-prime reserve and the cost of irregular primes can be chosen
uniformly within the remaining window loss. -/
theorem windowPrimeBudgetParameters (ε : ℝ) (hε : 0 < ε) :
    ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧ κ ≤ 1 ∧ κ*(1+5*γ) ≤ γ/2 ∧
      ∀ a q : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ q → q ≤ 5 →
        (a+2*γ)*(q+8*κ) ≤ a*q+ε/10 := by
  let γ := min (ε/200) (1/10)
  let κ := γ/20
  have γp : 0 < γ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have γsmall : γ ≤ 1/10 := min_le_right ..
  have γeps : γ ≤ ε/200 := min_le_left ..
  have κp : 0 < κ := by dsimp [κ]; positivity
  refine ⟨γ,κ,γp,κp,by dsimp [κ]; linarith,?_,?_⟩
  · have h : κ*(1+5*γ) ≤ κ*(3/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [γsmall]) κp.le
    dsimp only [κ] at h ⊢
    linarith
  · intro a q ha amax hq qmax
    have width : 8*κ*(a+2*γ) ≤ 8*κ*(6/5) :=
      mul_le_mul_of_nonneg_left (by linarith only [amax,γsmall]) (by positivity)
    have dim : 2*γ*q ≤ 2*γ*5 := mul_le_mul_of_nonneg_left qmax (by positivity)
    dsimp only [κ] at width ⊢
    nlinarith only [width,dim,γeps,γp]

/-- The bound on the full layer budget bounds the largest cumulative
threshold, since the initial box exponent and each threshold are nonnegative. -/
theorem windowCumulativeExponent_le_one (ρ : Fin 5 → ℝ) (m j : ℝ)
    (last : 0 ≤ ρ 4) (layer : 5*j ≤ m) (budget : layerBudget m j ρ ≤ 1) :
    cumulativeExponent ρ 0 ≤ 1 := by
  obtain ⟨lower,mono⟩ := windowCumulativeExponent ρ
  have nonneg (k : Fin 5) : 0 ≤ cumulativeExponent ρ k :=
    last.trans ((lower 4).trans (mono (Fin.le_last k)))
  have le := single_le_sum (f := cumulativeExponent ρ) (fun k _ => nonneg k) (mem_univ (0:Fin 5))
  unfold layerBudget at budget
  linarith

end
end SquareFreeQuintic
