/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-! Field-uniform ideal divisor count for the splitting field. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset NumberField UniqueFactorizationMonoid
open scoped NumberField
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private def IdealDivisorBound (I : Ideal (𝓞 K)) (n : ℕ) : Prop :=
  ∃ Z : Finset (Ideal (𝓞 K)), Z.card≤n ∧ ∀ J, J∣I → J∈Z

omit [NumberField K] in
private theorem idealBoundOne : IdealDivisorBound (1 : Ideal (𝓞 K)) 1 := by
  classical
  refine ⟨{1},by simp,fun J h => ?_⟩
  simpa using Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h)

private theorem idealBoundMul {I J : Ideal (𝓞 K)} {s t : ℕ} (h : IdealDivisorBound I s)
    (g : IdealDivisorBound J t) : IdealDivisorBound (I*J) (s*t) := by
  classical
  obtain ⟨U,ub,hu⟩ := h
  obtain ⟨V,vb,hv⟩ := g
  refine ⟨(U ×ˢ V).image (fun w => w.1*w.2),card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul ub vb),?_⟩
  intro Q q
  obtain ⟨a,b,ad,bd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul q
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hu a ad,hv b bd⟩,rfl⟩

private theorem primePowerMenu (factors : Multiset (Ideal (𝓞 K))) (a : ℕ)
    (primes : ∀ Q∈factors, Prime Q) : IdealDivisorBound (factors.prod^a) ((a+1)^factors.card) := by
  classical
  induction factors using Multiset.induction_on with
  | empty => simpa only [Multiset.prod_zero,one_pow,Multiset.card_zero,pow_zero] using (idealBoundOne (K := K))
  | cons Q s ih =>
    have first : IdealDivisorBound (Q^a) (a+1) := by
      refine ⟨(range (a+1)).image (fun i => Q^i),card_image_le.trans (by simp),?_⟩
      intro J h
      obtain ⟨i,hi,eqn⟩ := (dvd_prime_pow (primes Q (by simp)) a).mp h
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),(associated_iff_eq.mp eqn).symm⟩
    simpa [mul_pow,pow_succ,mul_comm] using idealBoundMul first (ih fun q h => primes q (by simp [h]))

private theorem primeFactorsCard (p : ℕ) (hp : p.Prime) :
    (normalizedFactors (Ideal.span {(p:𝓞 K)})).card ≤ Module.finrank ℚ K := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(p:𝓞 K)}
  let s := normalizedFactors I
  have nz : I≠⊥ := by simpa [I,Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr hp.ne_zero : (p:𝓞 K)≠0)
  have hnorm : I.absNorm = p^Module.finrank ℚ K := by simp only [I,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have normDiv (Q) (hQ : Q∈s) : p∣Ideal.absNorm Q := by
    have h := map_dvd Ideal.absNorm (dvd_of_mem_normalizedFactors hQ)
    rw [hnorm] at h
    obtain ⟨i,_,eqn⟩ := (Nat.dvd_prime_pow hp).mp h
    have live : i≠0 := by
      intro van
      have top := Ideal.absNorm_eq_one_iff.mp (eqn.trans (by simp [van]))
      exact (prime_of_normalized_factor Q hQ).not_isUnit (Ideal.isUnit_iff.mpr top)
    rw [eqn]
    exact dvd_pow_self p live
  have div (t : Multiset (Ideal (𝓞 K))) (h : ∀ Q∈t,p∣Ideal.absNorm Q) :
      p^t.card ∣ Ideal.absNorm t.prod := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons Q t ih =>
      simpa [pow_succ',map_mul] using mul_dvd_mul (h Q (by simp)) (ih fun q hq => h q (by simp [hq]))
  have all := div s normDiv
  rw [show s.prod=I from Ideal.prod_normalizedFactors_eq_self nz,hnorm] at all
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp all

/-- For every number field of degree at most D, the integral ideal divisors
of (m) form a set of size at most τ(m)^D, uniformly even at ramified primes. -/
theorem curveIdealDivisorCount (K : Type*) [Field K] [NumberField K] (D m : ℕ)
    (deg : Module.finrank ℚ K≤D) (nz : m≠0) :
    ∃ Z : Finset (Ideal (𝓞 K)), Z.card≤m.divisors.card^D ∧ ∀ J, J∣Ideal.span {(m:𝓞 K)} → J∈Z := by
  classical
  change IdealDivisorBound _ _
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp _ =>
    let I : Ideal (𝓞 K) := Ideal.span {(p:𝓞 K)}
    let s := normalizedFactors I
    have live : I≠⊥ := by simpa [I,Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr hp.ne_zero : (p:𝓞 K)≠0)
    obtain ⟨Z,size,cover⟩ := primePowerMenu s a (fun Q h => prime_of_normalized_factor Q h)
    refine ⟨Z,?_,?_⟩
    · rw [Nat.divisors_prime_pow hp,card_map,card_range]
      exact size.trans (Nat.pow_le_pow_right (by omega) ((primeFactorsCard (K := K) p hp).trans deg))
    · intro J h
      apply cover
      simpa only [show s.prod=I from Ideal.prod_normalizedFactors_eq_self live,I,Ideal.span_singleton_pow,←Nat.cast_pow] using h
  | zero => exact (nz rfl).elim
  | one => simpa using (idealBoundOne (K := K))
  | coprime a b _ _ cop left right =>
    have l := left (left_ne_zero_of_mul nz)
    have r := right (right_ne_zero_of_mul nz)
    simpa only [Nat.cast_mul,←Ideal.span_singleton_mul_span_singleton,cop.card_divisors_mul,mul_pow] using idealBoundMul l r

/-- The implied divisor constant depends only on the degree bound and ε. -/
theorem curveIdealDivisorEstimate (D : ℕ) {ε : ℝ} (pos : 0<ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K≤D →
      ∀ m : ℕ, m≠0 → ∃ Z : Finset (Ideal (𝓞 K)), (Z.card:ℝ)≤B*(m:ℝ)^ε ∧
        ∀ J, J∣Ideal.span {(m:𝓞 K)} → J∈Z := by
  obtain ⟨B,hB,est⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow D pos
  refine ⟨B,hB,?_⟩
  intro K _ _ deg m nz
  obtain ⟨Z,size,cover⟩ := curveIdealDivisorCount K D m deg nz
  exact ⟨Z,(show (Z.card:ℝ)≤(m.divisors.card:ℝ)^D by exact_mod_cast size).trans (est m nz),cover⟩

end
end SquareFreeQuintic
