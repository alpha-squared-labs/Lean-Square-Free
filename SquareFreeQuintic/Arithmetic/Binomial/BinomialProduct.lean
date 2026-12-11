/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Sieve
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-! Integer arithmetic for the finite Euler product. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Mathlib.Tactic.Primality

/-- The number of roots at a prime for c = 2, using modular exponentiation. -/
def binomialTwoRoots (p : ℕ) : ℕ :=
  if p = 2 || p = 5 then 0
  else if (p-1)%5 = 0 then if powMod (p-2) ((p-1)/5) p = 1 then 5 else 0
  else 1

theorem binomialTwoRoots_correct (p : ℕ) (hp : p.Prime) :
    binomialTwoRoots p = rootCount (binomial 2) (p^2) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [binomial_local_roots 2 p hp]
  by_cases h2 : p = 2
  · subst p; norm_num [binomialTwoRoots]
  by_cases h5 : p = 5
  · subst p; norm_num [binomialTwoRoots]
  have nd : ¬(p : ℤ) ∣ 2 := fun h => h2 <| (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h)
  simp only [h2,h5,nd,ite_false,binomialTwoRoots,decide_false,Bool.false_or,Bool.false_eq_true]
  have hg := (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 5 (p-1))
  by_cases h : (p-1)%5 = 0
  · have gcd : Nat.gcd 5 (p-1) = 5 := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h)
    have cast : ((p-2 : ℕ) : ZMod p) = -2 := by rw [Nat.cast_sub hp.two_le]; simp
    have modone : powMod (p-2) ((p-1)/5) p = 1 ↔ (-2 : ZMod p)^((p-1)/5) = 1 := by
      rw [powMod_def, ← cast, ← Nat.cast_pow, ← (ZMod.val_injective p).eq_iff]
      simp only [ZMod.val_natCast,ZMod.val_one'' hp.ne_one]
    simp [h,gcd,modone]
  · have gcd : Nat.gcd 5 (p-1) = 1 := hg.resolve_right fun g =>
      h (Nat.mod_eq_zero_of_dvd (g ▸ Nat.gcd_dvd_right 5 (p-1)))
    have ne : (-2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := fun z => nd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
      simpa using this
    simp [h,gcd,ZMod.pow_card_sub_one_eq_one ne]

noncomputable section

/-- Composite indices contribute a factor of one to the natural-indexed product. -/
def binomialTwoFactor (n : ℕ) : ℝ :=
  if h : n.Prime then localFactor (binomial 2) ⟨n,h⟩ else 1

end

private theorem factorBounds (n : ℕ) : 0 ≤ binomialTwoFactor n ∧ binomialTwoFactor n ≤ 1 := by
  unfold binomialTwoFactor
  split_ifs with h
  · exact localFactor_mem_unitInterval _ _
  · norm_num

/-- For 1000 < n ≤ 10⁶ every composite n has a prime factor in 1000!. -/
def primeThroughMillion (n : ℕ) : Bool :=
  if n ≤ 1000 then decide n.Prime else Nat.gcd n (Nat.factorial 1000) == 1

private theorem primeThroughMillion_iff {n : ℕ} (bound : n ≤ 1000000) :
    primeThroughMillion n = true ↔ n.Prime := by
  unfold primeThroughMillion
  split_ifs with h
  · simp
  rw [beq_iff_eq]
  change n.Coprime (Nat.factorial 1000) ↔ _
  rw [Nat.coprime_factorial_iff (by omega)]
  refine ⟨fun large => by
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    nlinarith,fun hp => by rw [hp.minFac_eq]; omega⟩

/-- Round each multiplication down, leaving composite indices unchanged. -/
def binomialProductStep (n v : ℕ) : ℕ :=
  if n%2 = 0 || n%5 = 0 then v
  else if primeThroughMillion n then v*(n*n-binomialTwoRoots n)/(n*n) else v

private theorem stepBounds (n v : ℕ) (hn : n ≤ 1000000) :
    (binomialProductStep n v : ℝ) ≤ v * binomialTwoFactor n ∧
    (v : ℝ) * binomialTwoFactor n ≤ binomialProductStep n v + 1 := by
  by_cases prime : n.Prime
  · have live := (primeThroughMillion_iff hn).mpr prime
    have val : binomialTwoFactor n = 1-(binomialTwoRoots n : ℝ)/(n:ℝ)^2 := by
      simp [binomialTwoFactor,prime,localFactor,binomialTwoRoots_correct n prime]
    rw [val]
    by_cases h : n%2 = 0 ∨ n%5 = 0
    · rcases h with h|h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp (Nat.dvd_of_mod_eq_zero h)
        simp [binomialProductStep,binomialTwoRoots]
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp (Nat.dvd_of_mod_eq_zero h)
        norm_num [binomialProductStep,binomialTwoRoots]
    · push Not at h
      simp only [binomialProductStep,h.1,h.2,decide_false,Bool.false_or,Bool.false_eq_true,ite_false,live,ite_true]
      have le : binomialTwoRoots n ≤ n*n := by
        rw [binomialTwoRoots_correct n prime,← sq]
        simpa only [rootCount,card_range] using (card_filter_le (range (n^2)) (fun r : ℕ => ((n^2 : ℕ) : ℤ) ∣ (binomial 2).eval (r:ℤ)))
      let a := v*(n*n-binomialTwoRoots n)
      let b := n*n
      have bp : (0:ℝ) < b := by exact_mod_cast Nat.mul_pos prime.pos prime.pos
      have e : (v:ℝ)*(1-(binomialTwoRoots n:ℝ)/(n:ℝ)^2) = (a:ℝ)/(b:ℝ) := by
        simp only [a,b,Nat.cast_mul,Nat.cast_sub le]
        field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast prime.ne_zero]
      rw [e]
      constructor
      · apply (le_div_iff₀ bp).mpr; exact_mod_cast Nat.div_mul_le_self a b
      · apply (div_le_iff₀ bp).mpr
        exact_mod_cast (Nat.lt_mul_div_succ a (Nat.mul_pos prime.pos prime.pos)).le.trans_eq (Nat.mul_comm ..)
  · have dead : primeThroughMillion n = false := Bool.eq_false_iff.mpr fun h => prime ((primeThroughMillion_iff hn).mp h)
    simp [binomialProductStep,binomialTwoFactor,prime,dead]

/-- Scan a half-open interval in ascending order. -/
def binomialProductScan (start : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | count+1, v => binomialProductScan (start+1) count (binomialProductStep start v)

theorem binomialProductScan_append (a b c v : ℕ) :
    binomialProductScan a (b+c) v = binomialProductScan (a+b) c (binomialProductScan a b v) := by
  induction b generalizing a v with
  | zero => simp [binomialProductScan]
  | succ b ih =>
    rw [show b+1+c = (b+c)+1 by omega,binomialProductScan,binomialProductScan,ih]
    rw [show a+1+b = a+(b+1) by omega]

theorem binomialProductScan_bounds (a count v : ℕ) (hn : a+count ≤ 1000000) :
    let P := ∏ i ∈ range count, binomialTwoFactor (a+i)
    (binomialProductScan a count v : ℝ) ≤ v*P ∧ v*P ≤ binomialProductScan a count v + count := by
  induction count generalizing a v with
  | zero => simp [binomialProductScan]
  | succ k ih =>
    let Q := ∏ i ∈ range k, binomialTwoFactor (a+1+i)
    have qp : 0 ≤ Q := prod_nonneg fun i _ => (factorBounds _).1
    have qu : Q ≤ 1 := prod_le_one₀ (fun i _ => (factorBounds _).1) (fun i _ => (factorBounds _).2)
    have h := ih (a+1) (binomialProductStep a v) (by omega)
    change _ ≤ _*Q ∧ _*Q ≤ _ at h
    have s := stepBounds a v (by omega)
    dsimp only
    rw [prod_range_succ',Nat.add_zero]
    simp only [binomialProductScan,Nat.cast_succ]
    have eqn (i : ℕ) : a+(i+1) = a+1+i := by omega
    rw [show (∏ i ∈ range k, binomialTwoFactor (a+(i+1))) = Q from prod_congr rfl fun i _ => congrArg _ (eqn i)]
    simp only [Nat.add_zero]
    change _ ≤ (v:ℝ)*(Q*binomialTwoFactor a) ∧ (v:ℝ)*(Q*binomialTwoFactor a) ≤ _
    constructor
    · nlinarith [h.1,mul_nonneg (sub_nonneg.mpr s.1) qp]
    · nlinarith [h.2,mul_nonneg (sub_nonneg.mpr s.2) qp]

end SquareFreeQuintic
