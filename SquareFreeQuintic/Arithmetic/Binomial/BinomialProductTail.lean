/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Binomial.BinomialProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The four arithmetic progressions in the infinite-product enclosure. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
open scoped Topology
noncomputable section

def binomialResidueWeight (r : ℕ) : ℝ :=
  if r = 1 then 5 else if r = 3 ∨ r = 7 ∨ r = 9 then 1 else 0

private theorem binomialResidueWeight_nonneg (r : ℕ) : 0 ≤ binomialResidueWeight r := by
  unfold binomialResidueWeight; split_ifs <;> norm_num

private theorem residueFactorBound (n : ℕ) (large : 1000000 ≤ n) :
    0 ≤ binomialTwoFactor n ∧ binomialTwoFactor n ≤ 1 ∧
    1-binomialTwoFactor n ≤ binomialResidueWeight (n%10)/(n:ℝ)^2 := by
  by_cases prime : n.Prime
  · have bounds := localFactor_mem_unitInterval (binomial 2) (⟨n,prime⟩ : Nat.Primes)
    have live : binomialTwoFactor n = localFactor (binomial 2) ⟨n,prime⟩ := dite_eq_left prime
    rw [live]
    refine ⟨bounds.1,bounds.2,?_⟩
    have odd : ¬2 ∣ n := fun d => (show n ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d).symm
    have five : ¬5 ∣ n := fun d => (show n ≠ 5 by omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp d).symm
    have choices : n%10 = 1 ∨ n%10 = 3 ∨ n%10 = 7 ∨ n%10 = 9 := by omega
    change 1-(1-((rootCount (binomial 2) (n^2):ℝ)/(n:ℝ)^2)) ≤ _
    rw [sub_sub_cancel,← binomialTwoRoots_correct n prime]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hn2 : n ≠ 2 := by omega
    have hn5 : n ≠ 5 := by omega
    rcases choices with h|h|h|h
    · simp [binomialResidueWeight,h,binomialTwoRoots,hn2,hn5,show (n-1)%5 = 0 by omega]
      split <;> norm_num
    all_goals simp [binomialResidueWeight,h,binomialTwoRoots,hn2,hn5,show (n-1)%5 ≠ 0 by omega]
  · simp only [binomialTwoFactor,dite_eq_right prime,zero_le_one,le_refl,sub_self,true_and]
    exact div_nonneg (binomialResidueWeight_nonneg _) (sq_nonneg _)

/-- First term plus the integral bound for one progression of spacing ten. -/
theorem progressionInverseSquare (a : ℝ) (pos : 0 < a) (k : ℕ) :
    (∑ i ∈ range k, 1/(a+10*i)^2) ≤ 1/a^2 + 1/(10*a) := by
  have shifted (t : ℕ) : (∑ i ∈ range t, 1/(a+10*((i:ℝ)+1))^2) ≤
      (1/a-1/(a+10*t))/10 := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,Nat.cast_succ]
      have x : 0 < a+10*(m:ℝ) := by positivity
      have y : 0 < a+10*((m:ℝ)+1) := by positivity
      have diff : 1/(a+10*((m:ℝ)+1))^2 ≤ (1/(a+10*m)-1/(a+10*((m:ℝ)+1)))/10 := by
        field_simp
        nlinarith
      linarith
  cases k with
  | zero => simp; positivity
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero]
    have h := shifted k
    have p : 0 ≤ 1/(a+10*(k:ℝ)) := by positivity
    rw [show 1/(10*a) = (1/a)/10 by ring]
    linarith

/-- The finite arithmetic progression majorant used after 10⁶. -/
def binomialTwoTailBound : ℝ :=
  ∑ r ∈ range 10, binomialResidueWeight r * (1/(1000000+(r:ℝ))^2 + 1/(10*(1000000+r)))

private theorem finiteTail (k : ℕ) :
    let Q := ∏ i ∈ range (10*k), binomialTwoFactor (1000000+i)
    1-binomialTwoTailBound ≤ Q ∧ Q ≤ 1 := by
  let f (i : ℕ) := binomialTwoFactor (1000000+i)
  let d (i : ℕ) := 1-f i
  have bound (i : ℕ) := residueFactorBound (1000000+i) (by omega)
  have deficit (j r : ℕ) (hr : r < 10) :
      d (10*j+r) ≤ binomialResidueWeight r * (1/(1000000+(r:ℝ)+10*j)^2) := by
    have h := (bound (10*j+r)).2.2
    have m : (1000000+(10*j+r))%10 = r := by omega
    rw [m] at h
    simpa only [d,f,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,one_mul,
      show (1000000:ℝ)+(10*j+r) = 1000000+r+10*j by ring] using h
  have grouped (t : ℕ) : (∑ i ∈ range (10*t), d i) =
      ∑ j ∈ range t, ∑ r ∈ range 10, d (10*j+r) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (fun j => ∑ r ∈ range 10, d (10*j+r))]
  have total : (∑ i ∈ range (10*k), d i) ≤ binomialTwoTailBound := by
    rw [grouped,sum_comm]
    apply sum_le_sum
    intro r hr
    exact (sum_le_sum (fun j _ => deficit j r (mem_range.mp hr))).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (progressionInverseSquare _ (by positivity) k) (binomialResidueWeight_nonneg r))
  have lower (s : Finset ℕ) : 1-∏ i ∈ s, f i ≤ ∑ i ∈ s, d i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      have p : (∏ j ∈ s, f j) ≤ 1 := prod_le_one₀ (fun j _ => (bound j).1) (fun j _ => (bound j).2.1)
      change 1 - _ ≤ 1 - f i + _
      nlinarith [mul_nonneg (sub_nonneg.mpr (bound i).2.1) (sub_nonneg.mpr p)]
  dsimp only
  change 1-binomialTwoTailBound ≤ ∏ i ∈ range (10*k), f i ∧ _ ≤ _
  exact ⟨by linarith [lower (range (10*k))],prod_le_one₀ (fun j _ => (bound j).1) (fun j _ => (bound j).2.1)⟩

/-- The convergent prime product lies between the computed partial product
and its relative correction by the sum of the four progression bounds. -/
theorem binomialTwoTailEnclosure (hs : (rationalPolynomial (binomial 2)).Separable) :
    let P := ∏ n ∈ range 1000000, binomialTwoFactor n
    P*(1-binomialTwoTailBound) ≤ density (binomial 2) ∧ density (binomial 2) ≤ P := by
  have h : HasProd (binomialTwoFactor ∘ (Subtype.val : Nat.Primes → ℕ)) (density (binomial 2)) := by
    have eqn : (binomialTwoFactor ∘ (Subtype.val : Nat.Primes → ℕ)) = localFactor (binomial 2) :=
      funext fun p => dite_eq_left p.property
    rw [eqn]; exact localProduct_converges _ hs
  have mask : ({n | n.Prime} : Set ℕ).mulIndicator binomialTwoFactor = binomialTwoFactor := by
    funext n; by_cases hn : n.Prime <;> simp [Set.mulIndicator,binomialTwoFactor,hn]
  have hnat := (hasProd_subtype_iff_mulIndicator (s := {n : ℕ | n.Prime}) (f := binomialTwoFactor)).mp h
  rw [mask] at hnat
  have cofinal : Tendsto (fun k : ℕ => 1000000+10*k) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n; exact ⟨n,fun k hk => by omega⟩
  have lim := hnat.tendsto_prod_nat.comp cofinal
  intro P
  have pn : 0 ≤ P := prod_nonneg fun n _ => by
    unfold binomialTwoFactor; split_ifs with prime
    · exact (localFactor_mem_unitInterval _ _).1
    · norm_num
  refine ⟨ge_of_tendsto lim (.of_forall fun k => ?_),le_of_tendsto lim (.of_forall fun k => ?_)⟩
  · dsimp only [Function.comp_apply]
    rw [prod_range_add]; exact mul_le_mul_of_nonneg_left (finiteTail k).1 pn
  · dsimp only [Function.comp_apply]
    rw [prod_range_add]; exact mul_le_of_le_one_right pn (finiteTail k).2

end
end SquareFreeQuintic
