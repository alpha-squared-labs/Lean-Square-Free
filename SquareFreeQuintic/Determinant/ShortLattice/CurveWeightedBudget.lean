/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.CurveWeightedDeterminant
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PrimePools

/-! Uniform degree and auxiliary prime for the two unequal heights. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
noncomputable section

/-- A bounded-height divisor obstruction excludes only boundedly many primes
larger than X^δ, even when the lower end of the prime pool moves with P. -/
theorem curveWeightedGoodPrime (u δ : ℝ) (pos : 0<δ) :
    ∃ c : ℝ,1≤c ∧ ∀ X W : ℝ,1<X → X^δ≤W → ∀ M : ℤ,M≠0 → |(M:ℝ)|≤X^u →
      ∃ q : ℕ,q.Prime ∧ IsCoprime (q:ℤ) M ∧ W≤q ∧ (q:ℝ)≤c*W := by
  let n := ⌊u/δ⌋₊+1
  refine ⟨2^(1*n+1),one_le_pow₀ (by norm_num),?_⟩
  intro X W one lo M nz size
  obtain ⟨P,card,_,pool⟩ := disjoint_prime_pools 1 n W ((Real.one_le_rpow one.le pos.le).trans lo)
  by_contra! no
  have all (p) (mem : p∈P 0) : (p:ℤ)∣M := by
    obtain ⟨hp,lp,up⟩ := pool 0 p mem
    by_contra notdiv
    exact (no p hp (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr notdiv) lp).not_ge up
  have bound := card_large_prime_divisors_le_floor M nz (P 0) (fun p hp => (pool 0 p hp).1) all
    X δ u one pos (fun p hp => lo.trans (pool 0 p hp).2.1) size
  rw [card] at bound
  omega

private theorem pairWeights (k : ℕ) :
    let n := 2*k+1
    (∑ i : Fin n,(Ioi i).card)=n*k ∧ (∑ i : Fin n,i.val)=n*k := by
  let n := 2*k+1
  have term (i : Fin n) : (Ioi i).card=i.rev.val := by simp [Fin.card_Ioi,Fin.val_rev]; omega
  have rev : (∑ i : Fin n,(Ioi i).card)=∑ i : Fin n,i.val := by
    simp_rw [term]
    exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => i.val)
  have sum : (∑ i : Fin n,(Ioi i).card)+(∑ i : Fin n,i.val)=n*(2*k) := by
    rw [←sum_add_distrib]
    have h (i : Fin n) : (Ioi i).card+i.val=2*k := by rw [Fin.card_Ioi]; have := i.isLt; dsimp [n] at *; omega
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [rev,show n*(2*k)=n*k+n*k by ring] at sum
  have eqn : (∑ i : Fin n,i.val)=n*k := by omega
  exact ⟨rev.trans eqn,eqn⟩

/-- A single number of columns works before X, the prime segment and the
curve are chosen. R is an upper bound for the b-th root of the right height. -/
theorem curveWeightedThreshold (M : ℕ) (δ : ℝ) (pos : 0<δ) :
    ∃ n : ℕ,0 < n ∧ ∀ᶠ X : ℝ in atTop, ∀ b : ℕ,0<b → b≤M → ∀ U V R : ℝ,
      0≤U → U≤X^2 → 0≤V → V≤R^b → 1≤R →
      (n.factorial:ℝ)*(∏ j : Fin n,U^(j.val%b)*V^(j.val/b)) <
        (R*X^δ)^(∑ i : Fin n,(Ioi i).card) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(M:ℝ)+1)/δ)
  let n := 2*k+1
  have pn : 0 < n := by dsimp [n]; omega
  obtain ⟨pairs,weights⟩ := pairWeights k
  refine ⟨n,pn,?_⟩
  filter_upwards [eventually_gt_atTop (max (n.factorial:ℝ) 1)] with X large b pb cap U V R pu Ubound pv Vbound r
  have one : 1<X := (le_max_right ..).trans_lt large
  have xp := zero_lt_one.trans one
  have rp := zero_lt_one.trans_le r
  have column (j : Fin n) : U^(j.val%b)*V^(j.val/b)≤(X^2)^M*R^j.val := by
    apply mul_le_mul ((pow_le_pow_left₀ pu Ubound _).trans (pow_le_pow_right₀ (one_le_pow₀ one.le) ((Nat.mod_lt _ pb).le.trans cap)))
      ((pow_le_pow_left₀ pv Vbound _).trans ?_) (pow_nonneg pv _) (by positivity)
    rw [←pow_mul]
    exact pow_le_pow_right₀ r (Nat.mul_div_le ..)
  have prod := Finset.prod_le_prod₀ (s := univ) (fun (j : Fin n) _ => mul_nonneg (pow_nonneg pu _) (pow_nonneg pv _)) (fun j _ => column j)
  have costEq : (∏ j : Fin n,(X^2)^M*R^j.val)=((X^2)^M)^n*R^(n*k) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,weights]
  rw [costEq] at prod
  have nk : 0 < (n:ℝ) := by exact_mod_cast pn
  have slack := (div_lt_iff₀ pos).mp hk
  have slack' : 1+2*(M:ℝ)*n≤δ*((n:ℝ)*k) := by
    have h := mul_le_mul_of_nonneg_right slack.le nk.le
    have n1 : 1≤(n:ℝ) := by exact_mod_cast pn
    nlinarith
  have absorb : (n.factorial:ℝ)*((X^2)^M)^n < (X^δ)^(n*k) := by
    calc
      _ < X*((X^2)^M)^n := mul_lt_mul_of_pos_right ((le_max_left ..).trans_lt large) (by positivity)
      _ = X^(1+2*(M:ℝ)*n) := by
        rw [Real.rpow_add xp,Real.rpow_one,Real.rpow_mul xp.le,Real.rpow_natCast,Real.rpow_mul xp.le,Real.rpow_natCast]
        norm_num
      _ ≤ X^(δ*((n:ℝ)*k)) := Real.rpow_le_rpow_of_exponent_le one.le slack'
      _ = _ := by rw [Real.rpow_mul xp.le,←Nat.cast_mul,Real.rpow_natCast]
  calc
    _ ≤ (n.factorial:ℝ)*(((X^2)^M)^n*R^(n*k)) := mul_le_mul_of_nonneg_left prod (by positivity)
    _ < (R*X^δ)^(n*k) := by rw [←mul_assoc,mul_pow,mul_comm (R^_)]; exact mul_lt_mul_of_pos_right absorb (pow_pos rp _)
    _ = _ := by rw [pairs]

end
end SquareFreeQuintic
