/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Tactic

/-! Shift invariance and the minimal-component formula on positive integral rays. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial
open scoped Topology Pointwise
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem zeroBlockPiece {h : ℕ} {P : Ideal (BiPoly h)} {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (zero : (∀ i, X (.inl i) ∈ P) ∨ (∀ i, X (.inr i) ∈ P)) : conePieceDimension P (a,b)=0 := by
  let q := Ideal.Quotient.mk P
  rw [coneQuotientHilbert,biHilbert,biMonomialSpanPowers]
  have van {z : Fin h → BiPoly h} (hz : ∀ i,z i∈P) :
      Submodule.span ℂ (Set.range fun i => q (z i))=⊥ := by
    apply bot_unique (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz i)
  rcases zero with H|H
  · rw [van H,Submodule.bot_pow ha.ne',Submodule.bot_mul]; simp
  · rw [van H,Submodule.bot_pow hb.ne',Submodule.mul_bot]; simp

private theorem positiveMono {h : ℕ} {P : Ideal (BiPoly h)} (hp : P.IsPrime)
    (hom : P.IsHomogeneous (coneDegreeSpace h)) {d e : ℤ × ℤ}
    (pos : 0<d.1 ∧ 0<d.2) (le : d≤e) : conePieceDimension P d ≤ conePieceDimension P e := by
  classical
  by_cases live : (∃ i, X (.inl i) ∉ P) ∧ (∃ j, X (.inr j) ∉ P)
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := live
    let a := (e.1-d.1).toNat
    let b := (e.2-d.2).toNat
    have gap : e-d=((a:ℤ),(b:ℤ)) := Prod.ext (Int.toNat_of_nonneg (sub_nonneg.mpr le.1)).symm
      (Int.toNat_of_nonneg (sub_nonneg.mpr le.2)).symm
    let f : BiPoly h := X (.inl i)^a*X (.inr j)^b
    have degree : f ∈ coneDegreeSpace h (e-d) := by
      rw [gap]
      simpa [f,coneBlockWeight,Prod.smul_mk] using
        (((isWeightedHomogeneous_X ℂ (coneBlockWeight (h := h)) (.inl i)).pow a).mul
          ((isWeightedHomogeneous_X ℂ (coneBlockWeight (h := h)) (.inr j)).pow b))
    have nz : f ∉ P := fun hf => (hp.mem_or_mem hf).elim (fun m => hi (hp.mem_of_pow_mem _ m))
      (fun m => hj (hp.mem_of_pow_mem _ m))
    have cut := conePieceCut P hp hom degree nz e
    rw [sub_sub_cancel] at cut
    have nn : 0 ≤ conePieceDimension (P ⊔ Ideal.span {f}) e := Nat.cast_nonneg _
    exact sub_nonneg.mp (cut ▸ nn)
  · push Not at live
    have zero : (∀ i, X (.inl i) ∈ P) ∨ (∀ i, X (.inr i) ∈ P) := by
      by_cases left : ∀ i, X (.inl i) ∈ P
      · exact Or.inl left
      · push Not at left; exact Or.inr (live left)
    obtain ⟨x,y⟩ := d
    obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le pos.1.le
    obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le pos.2.le
    change (0:ℤ)<a ∧ (0:ℤ)<b at pos
    rw [zeroBlockPiece (a := a) (b := b) (by exact_mod_cast pos.1) (by exact_mod_cast pos.2) zero]
    exact Nat.cast_nonneg _

private theorem moveIndex (H : ℕ → ℝ) (r : ℕ) {v : ℝ}
    (lim : Tendsto (fun n : ℕ => H n/(n:ℝ)^r) atTop (𝓝 v)) (g : ℕ → ℕ)
    (go : Tendsto g atTop atTop) (ratio : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => H (g n)/(n:ℝ)^r) atTop (𝓝 v) := by
  have out := (lim.comp go).mul (ratio.pow r)
  simp only [one_pow,mul_one] at out
  apply out.congr'
  filter_upwards [go.eventually (eventually_gt_atTop 0)] with n hn
  dsimp
  rw [div_pow]
  field_simp [(Nat.cast_pos.mpr hn : 0 < (g n:ℝ)).ne']

/-- Every fixed integer bidegree shift preserves a normalized prime-quotient
limit on a positive integral ray. This includes primes containing a whole block. -/
theorem conePrimeRayShift {h : ℕ} {P : Ideal (BiPoly h)} (hp : P.IsPrime)
    (hom : P.IsHomogeneous (coneDegreeSpace h)) (A B : ℕ) (ha : 0<A) (hb : 0<B) (r : ℕ) (v : ℝ)
    (lim : Tendsto (fun n : ℕ => conePieceDimension P ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^r) atTop (𝓝 v))
    (s : ℤ × ℤ) : Tendsto (fun n : ℕ => conePieceDimension P (((n:ℤ)*A,(n:ℤ)*B)-s)/(n:ℝ)^r) atTop (𝓝 v) := by
  let k := s.1.natAbs+s.2.natAbs
  have bx : |s.1|≤(k:ℤ) := by simp [k]
  have by' : |s.2|≤(k:ℤ) := by simp [k]
  let H (n : ℕ) := conePieceDimension P ((n:ℤ)*A,(n:ℤ)*B)
  have zero : Tendsto (fun n : ℕ => (k:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have lower : Tendsto (fun n : ℕ => H (n-k)/(n:ℝ)^r) atTop (𝓝 v) := by
    apply moveIndex H r lim _ (tendsto_sub_atTop_nat k)
    have t := (tendsto_const_nhds (x := (1:ℝ))).sub zero
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Nat.cast_sub hn.le,sub_div,div_self (Nat.cast_ne_zero.mpr (by omega))]
  have upper : Tendsto (fun n : ℕ => H (n+k)/(n:ℝ)^r) atTop (𝓝 v) := by
    apply moveIndex H r lim _ (tendsto_add_atTop_nat k)
    have t := (tendsto_const_nhds (x := (1:ℝ))).add zero
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add n k,add_div,div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have bounds {c : ℕ} (hc : 0<c) {z : ℤ} (hz : |z|≤(k:ℤ)) {n : ℕ} (hn : k<n) :
      0<((n-k:ℕ):ℤ)*c ∧ ((n-k:ℕ):ℤ)*c≤(n:ℤ)*c-z ∧ (n:ℤ)*c-z≤((n+k:ℕ):ℤ)*c := by
    rw [Nat.cast_sub hn.le,Nat.cast_add n k]
    have ck : (k:ℤ)≤(k:ℤ)*c := by nlinarith [mul_nonneg (Int.natCast_nonneg k) (show (0:ℤ)≤(c:ℤ)-1 by omega)]
    obtain ⟨lo,hi⟩ := abs_le.mp hz
    refine ⟨mul_pos (by omega) (by exact_mod_cast hc),?_,?_⟩
    · rw [sub_mul]; exact sub_le_sub_left (hi.trans ck) _
    · rw [add_mul]; linarith only [lo,ck]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_gt_atTop k] with n hn
    have x := bounds ha bx hn
    have y := bounds hb by' hn
    exact div_le_div_of_nonneg_right (positiveMono hp hom ⟨x.1,y.1⟩ ⟨x.2.1,y.2.1⟩) (by positivity)
  · filter_upwards [eventually_gt_atTop k] with n hn
    have x := bounds ha bx hn
    have y := bounds hb by' hn
    exact div_le_div_of_nonneg_right (positiveMono hp hom ⟨x.1.trans_le x.2.1,y.1.trans_le y.2.1⟩ ⟨x.2.2,y.2.2⟩) (by positivity)

/-- All minimal primes over the cone ideal, including components on the irrelevant locus. -/
def coneMinimalComponents {h : ℕ} (I : Ideal (BiPoly h)) : Finset (PrimeSpectrum (BiPoly h)) :=
  ((Ideal.finite_minimalPrimes_of_isNoetherianRing (BiPoly h) I).preimage
    (show Set.InjOn PrimeSpectrum.asIdeal (PrimeSpectrum.asIdeal ⁻¹' I.minimalPrimes) from
      fun _ _ _ _ eqn => PrimeSpectrum.ext eqn)).toFinset

/-- On any positive integer ray, the leading coefficient of a quotient is
the sum of the unshifted component coefficients times their generic lengths.
The normalization exponent is common to all components and may give a zero
coefficient on lower-dimensional components. -/
theorem coneQuotientIntegralRayCycle {h : ℕ} (I : Ideal (BiPoly h)) (hom : I.IsHomogeneous (coneDegreeSpace h))
    (A B : ℕ) (ha : 0<A) (hb : 0<B) (r : ℕ) (v : PrimeSpectrum (BiPoly h) → ℝ)
    (piece : ∀ p ∈ coneMinimalComponents I, Tendsto
      (fun n : ℕ => conePieceDimension p.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^r) atTop (𝓝 (v p))) (s : ℤ × ℤ) :
    Tendsto (fun n : ℕ => conePieceDimension I (((n:ℤ)*A,(n:ℤ)*B)-s)/(n:ℝ)^r) atTop
      (𝓝 (∑ p ∈ coneMinimalComponents I, ((coneLocalQuotientLength I p).toNat : ℝ)*v p)) := by
  have mem (p : PrimeSpectrum (BiPoly h)) : p∈coneMinimalComponents I ↔ p.asIdeal∈I.minimalPrimes := by
    simp [coneMinimalComponents]
  have out := coneQuotientCycleLimit I hom _ mem (fun n : ℕ => ((n:ℤ)*A,(n:ℤ)*B))
    (fun n : ℕ => ((n:ℝ)^r)⁻¹) (fun n => by positivity) v (fun p hp t => by
      simpa only [div_eq_inv_mul] using conePrimeRayShift p.isPrime (minimalHomogeneous hom ((mem p).mp hp))
        A B ha hb r (v p) (piece p hp) t) s
  simpa only [div_eq_inv_mul] using out

end
end SquareFreeQuintic
