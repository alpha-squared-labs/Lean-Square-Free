/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.LocalRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace SquareFreeQuintic
open Polynomial Filter
noncomputable section

/-- Replace the representatives in [0,q) by the actual residue roots. -/
theorem rootCount_eq_natCard (F : IntPoly) (q : ℕ) [NeZero q] :
    rootCount F q = Nat.card {x : ZMod q // aeval x F = 0} := by
  classical
  have eval_cast (r : ℕ) : aeval (r : ZMod q) F = ((F.eval (r : ℤ) : ℤ) : ZMod q) := by
    simp [aeval_def]
  rw [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_bij (fun (r : ℕ) _ => (r : ZMod q))
  · intro r hr
    simpa [eval_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] using (Finset.mem_filter.mp hr).2
  · intro x hx y hy h
    simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] using congrArg ZMod.val h
  · intro x hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩, ZMod.natCast_zmod_val x⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eval_cast, ZMod.natCast_zmod_val]
    exact (Finset.mem_filter.mp hx).2

/-- Clear the two Bézout denominators over ℚ to get one fixed exceptional integer. -/
theorem integerBezoutOfCoprime (F G : IntPoly) (h : IsCoprime (rationalPolynomial F) (rationalPolynomial G)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ U V : IntPoly, U*F + V*G = C m := by
  obtain ⟨u,v,h⟩ := h
  let U := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  let V := IsLocalization.integerNormalization (nonZeroDivisors ℤ) v
  obtain ⟨a,ha,hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨b,hb,hv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  refine ⟨a*b, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp ha) (mem_nonZeroDivisors_iff_ne_zero.mp hb),
    C b * U, C a * V, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, U, V, hu, hv,
    Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  change u * F.map _ + v * G.map _ = 1 at h
  linear_combination C (algebraMap ℤ ℚ a) * C (algebraMap ℤ ℚ b) * h

theorem eventually_no_common_root (F G : IntPoly)
    (h : IsCoprime (rationalPolynomial F) (rationalPolynomial G)) :
    ∀ᶠ p : ℕ in atTop, ∀ x : ZMod p, aeval x F = 0 → aeval x G ≠ 0 := by
  obtain ⟨m,hm,U,V,hUV⟩ := integerBezoutOfCoprime F G h
  filter_upwards [eventually_gt_atTop m.natAbs] with p hp
  intro x hx hy
  have eqn := congrArg (aeval x) hUV
  have hmod : (m : ZMod p) = 0 := by simpa [hx, hy] using eqn.symm
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hmod
  exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hm) hp) (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

/-- Reduction modulo p is bijective on roots when their derivatives are units. -/
theorem simpleRootCount (F : IntPoly) (p : ℕ) [Fact p.Prime]
    (simple : ∀ x : ZMod p, aeval x F = 0 → aeval x F.derivative ≠ 0) :
    rootCount F (p^2) = rootCount F p := by
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have heval (G : IntPoly) (x : ZMod (p^2)) :
      π (aeval x G) = aeval (π x) G := (aeval_algHom_apply π.toIntAlgHom x G).symm
  have hsq (x : ZMod (p^2)) (hx : π x = 0) : x^2 = 0 := by
    have hr : (x.val : ZMod p) = 0 := by simpa only [π, ZMod.castHom_apply, ZMod.cast_eq_val] using hx
    have hd := pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hr) 2
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hder (x : ZMod (p^2)) (hx : aeval (π x) F = 0) : IsUnit (aeval x F.derivative) :=
    (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p 2 (by decide) _).mpr (by rw [heval]; exact simple _ hx)
  let red (x : {x : ZMod (p^2) // aeval x F = 0}) : {z : ZMod p // aeval z F = 0} :=
    ⟨π x.val, by rw [← heval, x.property, map_zero]⟩
  rw [rootCount_eq_natCard, rootCount_eq_natCard]
  apply Nat.card_congr (Equiv.ofBijective red ?_)
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ heq
    have hxy : π x = π y := congrArg Subtype.val heq
    have hy' : aeval (π y) F = 0 := by rw [← heval, hy, map_zero]
    have hz := hsq (x-y) (by rw [map_sub,hxy,sub_self])
    have hTaylor := aeval_add_of_sq_eq_zero F y (x-y) hz
    rw [add_sub_cancel, hx, hy, zero_add] at hTaylor
    exact Subtype.ext (sub_eq_zero.mp ((hder y hy').mul_right_eq_zero.mp hTaylor.symm))
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0)) z
    change π x = z at hx
    have hz' : aeval (π x) F = 0 := hx ▸ hz
    let u := (hder x hz').unit
    let y := -(aeval x F) * ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2))
    have hy : π y = 0 := by simp [y, heval, hz']
    refine ⟨⟨x+y, ?_⟩, Subtype.ext (by change π (x+y) = z; rw [map_add, hy, add_zero, hx])⟩
    rw [aeval_add_of_sq_eq_zero F x y (hsq y hy)]
    change _ + (u : ZMod (p^2)) * (-(aeval x F) * ↑u⁻¹) = 0
    simp [mul_left_comm]
/-- For separable `F`, at large `p` the counts mod `p` and `p²` agree and are ≤ `deg F`. -/
theorem goodPrimeRoots (F : IntPoly) (hF : (rationalPolynomial F).Separable) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      rootCount F (p ^ 2) = rootCount F p ∧ rootCount F p ≤ F.natDegree := by
  have hcop : IsCoprime (rationalPolynomial F) (rationalPolynomial F.derivative) := by
    simpa [rationalPolynomial, Separable, derivative_map] using hF
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by
    exact hF.ne_zero (by simp [h, rationalPolynomial]))
  filter_upwards [eventually_no_common_root F F.derivative hcop, eventually_gt_atTop F.leadingCoeff.natAbs] with p hsimple hp'
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨simpleRootCount F p hsimple, ?_⟩
  let G := F.map (Int.castRingHom (ZMod p))
  have hg : G ≠ 0 := by
    intro hz
    have hzero := congrArg (fun H : Polynomial (ZMod p) => H.coeff F.natDegree) hz
    have hdiv : (p : ℤ) ∣ F.leadingCoeff := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [G, coeff_map, coeff_zero, Int.coe_castRingHom, leadingCoeff] using hzero
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hlc) hp') (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
  classical
  rw [rootCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (card_le_degree_of_subset_roots (p := G) ?_).trans natDegree_map_le
  intro x hx
  exact (mem_roots hg).mpr (by simpa [G, IsRoot, eval_map, aeval_def] using (Finset.mem_filter.mp hx).2)

theorem coprimeRootCount (F : IntPoly) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    rootCount F (a*b) = rootCount F a * rootCount F b := by
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  simp only [rootCount_eq_natCard]
  let e := ZMod.chineseRemainder h
  let π₁ := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let π₂ := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  have he (x : ZMod (a*b)) : aeval x F = 0 ↔ aeval (e x).1 F = 0 ∧ aeval (e x).2 F = 0 := by
    change _ ↔ aeval (π₁ x) F = 0 ∧ aeval (π₂ x) F = 0
    have h₁ : aeval (π₁ x) F = π₁ (aeval x F) := aeval_algHom_apply π₁.toIntAlgHom x F
    have h₂ : aeval (π₂ x) F = π₂ (aeval x F) := aeval_algHom_apply π₂.toIntAlgHom x F
    rw [h₁, h₂]
    refine ⟨fun hx => by simp [hx], fun ⟨h₁,h₂⟩ => e.injective ?_⟩
    rw [map_zero]
    exact Prod.ext h₁ h₂
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv he).trans Equiv.subtypeProdEquivProd)

open Finset in
/-- Exact floor comparison for a single residue with real endpoints. -/
theorem residueIntervalBound (q : ℕ) [NeZero q] (x : ZMod q) (X : ℝ) (hX : 0 ≤ X) :
    |((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n : ZMod q) = x)).card -
      X / (q : ℝ)| ≤ 1 := by
  have hq : 0 < q := NeZero.pos _
  have floors (y : ℝ) (hy : 0 ≤ y) :
      ⌊((⌊y⌋₊ : ℚ) - x.val) / q⌋ = ⌊(y - x.val) / (q : ℝ)⌋ := by
    rw [Int.floor_div_natCast, Int.floor_div_natCast, Int.floor_sub_natCast, Int.floor_sub_natCast,
      Int.floor_natCast, Int.natCast_floor_eq_floor hy]
  have hfilter (n : ℕ) : (n : ZMod q) = x ↔ n ≡ x.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [hfilter]
  have hcard := Nat.Ioc_filter_modEq_card ⌊X⌋₊ ⌊2*X⌋₊ hq x.val
  rw [floors _ (by positivity), floors _ hX] at hcard
  have hab : ⌊(X - x.val) / (q : ℝ)⌋ ≤ ⌊(2*X - x.val) / (q : ℝ)⌋ := by
    apply Int.floor_mono
    gcongr
    linarith
  rw [max_eq_left (sub_nonneg.mpr hab)] at hcard
  have hreal := congrArg (Int.cast (R := ℝ)) hcard
  push_cast at hreal
  rw [hreal, show X / (q : ℝ) = (2*X - x.val)/q - (X-x.val)/q by ring]
  exact_mod_cast (Int.abs_floor_sub_floor_sub_lt ((X-x.val)/q) ((2*X-x.val)/q)).le
open Finset in
theorem residueSetIntervalBound (q : ℕ) [NeZero q] (s : Finset (ZMod q)) (X : ℝ) (hX : 0 ≤ X) :
    |((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n : ZMod q) ∈ s)).card -
      X * (s.card : ℝ) / (q : ℝ)| ≤ s.card := by
  let I := Ioc ⌊X⌋₊ ⌊2*X⌋₊
  rw [← sum_card_fiberwise_eq_card_filter I s (fun n : ℕ => (n : ZMod q)), Nat.cast_sum]
  have hsum : X * (s.card : ℝ) / (q : ℝ) = ∑ _ ∈ s, X/q := by simp; ring
  rw [hsum, ← sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simpa using (Finset.sum_le_sum (s := s) (fun x _ => residueIntervalBound q x X hX))

open Finset in
/-- CRT estimate with one period of error; includes the empty prime set. -/
theorem finiteSieveCRT (F : IntPoly) (s : Finset Nat.Primes) (X : ℝ) (hX : 0 ≤ X) :
    let survivors := {n : ℕ | X < (n : ℝ) ∧ (n : ℝ) ≤ 2*X ∧
      ∀ p ∈ s, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ)}
    |(survivors.ncard : ℝ) - X * ∏ p ∈ s, localFactor F p| ≤ ∏ p ∈ s, (p.val : ℝ)^2 := by
  classical
  let m (i : s) := i.val.val^2
  have hm (i : s) : 0 < m i := pow_pos i.val.property.pos _
  let (i : s) : NeZero (m i) := ⟨(hm i).ne'⟩
  let q := ∏ i : s, m i
  let : NeZero q := ⟨(prod_pos (fun i _ => hm i)).ne'⟩
  have cop : Pairwise (fun i j : s => (m i).Coprime (m j)) := by
    intro i j hij
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes i.val.property j.val.property).mpr (fun h => hij (Subtype.ext (Subtype.ext h)))
  let e := ZMod.prodEquivPi m cop
  let classes := univ.filter fun x : ZMod q => ∀ i : s, aeval (e x i) F ≠ 0
  have hn (n : ℕ) : (n : ZMod q) ∈ classes ↔ ∀ p ∈ s, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ) := by
    simp only [classes, mem_filter, mem_univ, true_and, Subtype.forall]
    apply forall_congr' (fun p => forall_congr' (fun hp => not_congr ?_))
    change aeval ((e (n : ZMod q)) ⟨p,hp⟩) F = 0 ↔ _
    rw [show (e (n : ZMod q)) ⟨p,hp⟩ = (n : ZMod (m ⟨p,hp⟩)) by rw [map_natCast]; rfl]
    simp [aeval_def, m, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have surv : {n : ℕ | X < (n : ℝ) ∧ (n : ℝ) ≤ 2*X ∧ ∀ p ∈ s, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ)} =
      ↑((Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter (fun n : ℕ => (n : ZMod q) ∈ classes)) := by
    ext n
    simp [hn, Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2*X), and_assoc]
  have hcard (i : s) : Fintype.card {x : ZMod (m i) // aeval x F ≠ 0} = m i - rootCount F (m i) := by
    rw [Fintype.card_subtype_compl, ZMod.card, rootCount_eq_natCard, Nat.card_eq_fintype_card]
  have hclasses : classes.card = ∏ i : s, (m i - rootCount F (m i)) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr ((e.toEquiv.subtypeEquiv (fun x => Iff.rfl)).trans
      (Equiv.subtypePiEquivPi (β := fun i : s => ZMod (m i)) (p := fun i x => aeval x F ≠ 0)))).trans
        (by simp [Fintype.card_pi, hcard])
  have hr (i : s) : rootCount F (m i) ≤ m i := (card_filter_le _ _).trans_eq (card_range _)
  have hratio : (classes.card : ℝ) / q = ∏ p ∈ s, localFactor F p := by
    rw [hclasses, ← prod_coe_sort s (localFactor F), show (q : ℝ) = ∏ i : s, (m i : ℝ) by simp [q], Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [Nat.cast_sub (hr i), sub_div, div_self (by exact_mod_cast (hm i).ne')]
    simp [localFactor, m]
  have hq : (q : ℝ) = ∏ p ∈ s, (p.val : ℝ)^2 := by
    rw [← prod_coe_sort s (fun p : Nat.Primes => (p.val : ℝ)^2), Nat.cast_prod]
    simp only [m, Nat.cast_pow]
  dsimp only
  rw [surv, Set.ncard_coe_finset, ← hratio, ← hq, ← mul_div_assoc]
  exact (residueSetIntervalBound q classes X hX).trans (by exact_mod_cast (card_filter_le _ _).trans_eq (ZMod.card q))

theorem summableRootRatio (F : IntPoly) (hF : (rationalPolynomial F).Separable) :
    Summable (fun p : Nat.Primes => (rootCount F (p.val^2) : ℝ) / (p.val : ℝ)^2) := by
  have major := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype Nat.Prime
  apply (major.mul_left (F.natDegree : ℝ)).of_norm_bounded_eventually
  have he := (Subtype.val_injective (p := Nat.Prime)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at he
  filter_upwards [he.eventually (goodPrimeRoots F hF)] with p hp
  obtain ⟨hlift,hdeg⟩ := hp p.property
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hlift]
  dsimp
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg) (sq_nonneg _)

theorem localProduct_converges (F : IntPoly) (hF : (rationalPolynomial F).Separable) :
    HasProd (localFactor F) (density F) := by
  apply Multipliable.hasProd
  unfold localFactor
  simpa [localFactor, sub_eq_add_neg] using Real.multipliable_one_add_of_summable (summableRootRatio F hF).neg

theorem rootCount_eq_modulus_iff (F : IntPoly) (q : ℕ) [NeZero q] :
    rootCount F q = q ↔ ∀ n : ℤ, (q : ℤ) ∣ F.eval n := by
  classical
  have he (n : ℤ) : (q : ℤ) ∣ F.eval n ↔ aeval (n : ZMod q) F = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [aeval_def]
  rw [rootCount]
  conv_lhs => rhs; rw [← Finset.card_range q]
  rw [Finset.card_filter_eq_iff]
  constructor
  · intro h n
    let x := (n : ZMod q)
    have hr := (he (x.val : ℤ)).mp (h x.val (Finset.mem_range.mpr x.val_lt))
    simpa [he n, Int.cast_natCast, ZMod.natCast_zmod_val, x] using hr
  · exact fun h n _ => h n

theorem localFactor_zero_iff (F : IntPoly) (p : Nat.Primes) :
    localFactor F p = 0 ↔ ∀ n : ℤ, (p.val : ℤ)^2 ∣ F.eval n := by
  have pp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hzero : localFactor F p = 0 ↔ rootCount F (p.val^2) = p.val^2 := by
    rw [localFactor, sub_eq_zero, eq_comm, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast Iff.rfl
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [hzero, rootCount_eq_modulus_iff]
  push_cast
  rfl

open Finset in
theorem localFactor_mem_unitInterval (F : IntPoly) (p : Nat.Primes) :
    0 ≤ localFactor F p ∧ localFactor F p ≤ 1 := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hr : rootCount F (p.val^2) ≤ p.val^2 := (card_filter_le _ _).trans_eq (card_range _)
  exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hp)).mpr (by exact_mod_cast hr)),
    sub_le_self _ (by positivity)⟩

theorem localProduct_pos_iff (F : IntPoly) (hF : (rationalPolynomial F).Separable) :
    0 < density F ↔ ¬ fixedPrimeSquare F := by
  have hratio := summableRootRatio F hF
  constructor
  · rintro h ⟨p,hp,hd⟩
    have hzero := (localFactor_zero_iff F ⟨p,hp⟩).mpr hd
    exact h.ne' (tprod_of_exists_eq_zero ⟨_,hzero⟩)
  · intro h
    have hpos (p : Nat.Primes) : 0 < localFactor F p := by
      have hnn := (localFactor_mem_unitInterval F p).1
      exact lt_of_le_of_ne hnn (fun hz => h ⟨p.val,p.property,(localFactor_zero_iff F p).mp hz.symm⟩)
    have hlog := Real.summable_log_one_add_of_summable hratio.neg
    rw [density, ← Real.rexp_tsum_eq_tprod hpos (by simpa [localFactor, sub_eq_add_neg] using hlog)]
    exact Real.exp_pos _

theorem count_zero_of_obstruction (F : IntPoly) (h : fixedPrimeSquare F) (Y : ℝ) :
    squarefreeCount F Y = 0 := by
  obtain ⟨p, hp, hdiv⟩ := h
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  suffices {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ Squarefree (F.eval (n : ℤ))} = ∅ by
    simp [squarefreeCount, this]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨_, _, hs⟩
  exact hp'.not_isUnit (hs p (by simpa [sq] using hdiv n))

def SieveEstimate (F : IntPoly) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    |(smallSieveCount F X : ℝ) - density F * X| ≤ C * X / Real.log X

section
open Finset

def sievePrimes (Z : ℕ) : Finset Nat.Primes := Z.primesLE.subtype Nat.Prime

theorem mem_sievePrimes (p : Nat.Primes) (Z : ℕ) : p ∈ sievePrimes Z ↔ p.val ≤ Z := by
  exact Finset.mem_subtype.trans (Nat.mem_primesLE.trans (and_iff_left p.property))

/-- Bound a finite tail by the telescoping sum over all integers above the cutoff. -/
theorem inverseSquareTail (t : Finset Nat.Primes) {Z : ℕ} (hZ : 0 < Z)
    (ht : ∀ p ∈ t, Z < p.val) : (∑ p ∈ t, ((p.val : ℝ)^2)⁻¹) ≤ (Z : ℝ)⁻¹ := by
  let N := max Z (t.sup Subtype.val)
  have hsub : t.map (Function.Embedding.subtype Nat.Prime) ⊆ Ioc Z N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    exact mem_Ioc.mpr ⟨ht p hp, (le_sup hp).trans (le_max_right ..)⟩
  calc
    _ = ∑ n ∈ t.map (Function.Embedding.subtype Nat.Prime), ((n : ℝ)^2)⁻¹ := (sum_map ..).symm
    _ ≤ ∑ n ∈ Ioc Z N, ((n : ℝ)^2)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ _ := (sum_Ioc_inv_sq_le_sub hZ.ne' (le_max_left Z _)).trans (sub_le_self _ (by positivity))

/-- The product error is bounded even when a local factor vanishes. -/
theorem truncatedDensityError (F : IntPoly) (hs : (rationalPolynomial F).Separable)
    {Z : ℕ} (hZ : 0 < Z) (hgood : ∀ p : Nat.Primes, Z < p.val → rootCount F (p.val^2) ≤ F.natDegree) :
    |(∏ p ∈ sievePrimes Z, localFactor F p) - density F| ≤ F.natDegree / (Z : ℝ) := by
  let s := sievePrimes Z
  let a (p : Nat.Primes) := (rootCount F (p.val^2) : ℝ)/(p.val : ℝ)^2
  let f := localFactor F
  have h₀ (p) : 0 ≤ a p := by dsimp [a]; positivity
  have h₁ (p) : a p ≤ 1 := by have := (localFactor_mem_unitInterval F p).1; change 0 ≤ 1-a p at this; linarith
  have ha (t : Finset Nat.Primes) : 1 - ∏ p ∈ t, f p ≤ ∑ p ∈ t, a p := by
    have h := Multiset.one_sub_prod_map_one_sub_le_sum (s := t.val.map a)
      (fun x hx => by obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hx; exact h₀ p)
      (fun x hx => by obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hx; exact h₁ p)
    simpa only [Multiset.map_map, Function.comp_def, f, localFactor, a, Finset.prod, Finset.sum] using h
  have prod_le (t : Finset Nat.Primes) : ∏ p ∈ t, f p ≤ 1 :=
    prod_le_one₀ (fun p _ => (localFactor_mem_unitInterval F p).1) (fun p _ => (localFactor_mem_unitInterval F p).2)
  apply le_of_tendsto (((tendsto_const_nhds (x := ∏ p ∈ s, f p)).sub (localProduct_converges F hs)).abs)
  filter_upwards [eventually_ge_atTop s] with u hu
  let t := u \ s
  have hlarge (p) (hp : p ∈ t) : Z < p.val := lt_of_not_ge (fun h => (mem_sdiff.mp hp).2 ((mem_sievePrimes p Z).mpr h))
  have hdiff : (∏ p ∈ s, f p) - (∏ p ∈ u, f p) = (1 - ∏ p ∈ t, f p) * ∏ p ∈ s, f p := by
    rw [← prod_sdiff hu]; ring
  change |_ - ∏ p ∈ u, f p| ≤ _
  rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (prod_le t)) (prod_nonneg (fun p _ => (localFactor_mem_unitInterval F p).1)))]
  calc
    _ ≤ 1 - ∏ p ∈ t, f p := mul_le_of_le_one_right (sub_nonneg.mpr (prod_le t)) (prod_le s)
    _ ≤ ∑ p ∈ t, a p := ha t
    _ ≤ ∑ p ∈ t, (F.natDegree : ℝ) * ((p.val : ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hgood p (hlarge p hp)) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum, div_eq_mul_inv]; gcongr; exact inverseSquareTail t hZ hlarge

/-- The CRT period at the cutoff is at most `X^(2/5)`, using the upper
bound `Chebyshev.theta_le_log4_mul_x` for the prime logarithm sum. -/
theorem sievePeriodBound {Z : ℕ} {X : ℝ} (hX : 0 < X) (hZ : (Z : ℝ) ≤ Real.log X / 10) :
    (∏ p ∈ sievePrimes Z, (p.val : ℝ)^2) ≤ X^(2/5 : ℝ) := by
  have hpos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  apply (Real.log_le_log_iff (prod_pos (fun p _ => sq_pos_of_pos (hpos p))) (Real.rpow_pos_of_pos hX _)).mp
  rw [Real.log_prod (fun p _ => (sq_pos_of_pos (hpos p)).ne'), Real.log_rpow hX]
  simp_rw [Real.log_pow]
  have hsum : (∑ p ∈ sievePrimes Z, Real.log (p.val : ℝ)) = ∑ p ∈ Z.primesLE, Real.log (p : ℝ) :=
    sum_subtype_of_mem (fun n : ℕ => Real.log n) (fun _ => Nat.prime_of_mem_primesLE)
  rw [← mul_sum, hsum, ← Chebyshev.theta_eq_sum_primesLE_log]
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have htheta := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Z)).trans
    (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg Z))
  push_cast
  linarith

/-- Survivors and excluded root classes use the same half-open interval. -/
def sieveSurvivors (F : IntPoly) (X : ℝ) (s : Finset Nat.Primes) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊2*X⌋₊).filter fun n => ∀ p ∈ s, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ)

theorem sieveSurvivors_set (F : IntPoly) (X : ℝ) (hX : 0 ≤ X) (s : Finset Nat.Primes) :
    (sieveSurvivors F X s : Set ℕ) = {n : ℕ | X < (n : ℝ) ∧ (n : ℝ) ≤ 2*X ∧
      ∀ p ∈ s, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ)} := by
  ext n
  simp [sieveSurvivors, Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2*X), and_assoc]

theorem smallSieve_eq_card (F : IntPoly) {X : ℝ} (hX : 0 ≤ X) :
    smallSieveCount F X = (sieveSurvivors F X (sievePrimes ⌊X⌋₊)).card := by
  rw [← Set.ncard_coe_finset, sieveSurvivors_set F X hX]
  unfold smallSieveCount
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, mem_sievePrimes, Nat.le_floor_iff hX]
  exact and_congr_right' (and_congr_right' ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p,hp⟩⟩)

/-- Bound the loss of survivors from `Z < p ≤ X`. Each root class costs at
most `X/p² + 1`, and the sum of reciprocal squares is bounded by the
telescoping integer tail `1/Z`. -/
theorem mediumPrimeSieveError (F : IntPoly) {X : ℝ} (hX : 0 ≤ X) {Z : ℕ}
    (hZ : 0 < Z) (hle : Z ≤ ⌊X⌋₊)
    (hgood : ∀ p : Nat.Primes, Z < p.val → rootCount F (p.val^2) ≤ F.natDegree) :
    |((sieveSurvivors F X (sievePrimes Z)).card : ℝ) - smallSieveCount F X| ≤
      (F.natDegree : ℝ) * (X / Z + ⌊X⌋₊.primeCounting) := by
  classical
  let I := Ioc ⌊X⌋₊ ⌊2*X⌋₊
  let s := sievePrimes Z
  let t := sievePrimes ⌊X⌋₊
  let u := t \ s
  let bad (p : Nat.Primes) := I.filter fun n : ℕ => (p.val : ℤ)^2 ∣ F.eval (n : ℤ)
  have hsub : s ⊆ t := fun p hp => (mem_sievePrimes p _).mpr (((mem_sievePrimes p _).mp hp).trans hle)
  have hsurv : sieveSurvivors F X t ⊆ sieveSurvivors F X s := by
    intro n hn
    obtain ⟨hn, hall⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,fun p hp => hall p (hsub hp)⟩
  have hcover : sieveSurvivors F X s \ sieveSurvivors F X t ⊆ u.biUnion bad := by
    intro n hn
    obtain ⟨hsmall,hfull⟩ := mem_sdiff.mp hn
    obtain ⟨hI,hs⟩ := mem_filter.mp hsmall
    have hx : ¬ (∀ p ∈ t, ¬ (p.val : ℤ)^2 ∣ F.eval (n : ℤ)) := fun h => hfull (mem_filter.mpr ⟨hI,h⟩)
    push Not at hx
    obtain ⟨p,hp,hdiv⟩ := hx
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hp, fun h => hs p h hdiv⟩, mem_filter.mpr ⟨hI,hdiv⟩⟩
  have hlarge (p) (hp : p ∈ u) : Z < p.val := lt_of_not_ge (fun h => (mem_sdiff.mp hp).2 ((mem_sievePrimes p _).mpr h))
  have hbad (p : Nat.Primes) (hp : p ∈ u) : ((bad p).card : ℝ) ≤ F.natDegree * (X*((p.val : ℝ)^2)⁻¹+1) := by
    let q := p.val^2
    let : NeZero q := ⟨pow_ne_zero _ p.property.ne_zero⟩
    let roots := (univ : Finset (ZMod q)).filter (fun x => aeval x F = 0)
    have hroots : roots.card = rootCount F q := by
      rw [rootCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hmem (n : ℕ) : (n : ZMod q) ∈ roots ↔ (p.val : ℤ)^2 ∣ F.eval (n : ℤ) := by
      simp only [roots, mem_filter, mem_univ, true_and]
      rw [show aeval (n : ZMod q) F = ((F.eval (n : ℤ) : ℤ) : ZMod q) by simp [aeval_def],
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [q, Nat.cast_pow]
    have hr := (le_abs_self _).trans (residueSetIntervalBound q roots X hX)
    simp_rw [hmem] at hr
    rw [hroots] at hr
    change ((bad p).card : ℝ) - X * (rootCount F q : ℝ) / q ≤ rootCount F q at hr
    calc
      _ ≤ (rootCount F q : ℝ) * (X*((p.val : ℝ)^2)⁻¹+1) := by
        simp only [q, Nat.cast_pow, div_eq_mul_inv] at hr ⊢
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hgood p (hlarge p hp)) (by positivity)
  have hcard : u.card ≤ ⌊X⌋₊.primeCounting := by
    refine (card_le_card (sdiff_subset : u ⊆ t)).trans ?_
    change (⌊X⌋₊.primesLE.subtype Nat.Prime).card ≤ _
    rw [card_subtype, ← Nat.primesLE_card_eq_primeCounting]
    exact card_filter_le _ _
  rw [smallSieve_eq_card F hX, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card hsurv))]
  have hcount := (card_le_card hcover).trans card_biUnion_le
  rw [card_sdiff_of_subset hsurv] at hcount
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcount
  rw [Nat.cast_sub (card_le_card hsurv), Nat.cast_sum] at hreal
  calc
    _ ≤ _ := hreal
    _ ≤ ∑ p ∈ u, (F.natDegree : ℝ)*(X*((p.val : ℝ)^2)⁻¹+1) := sum_le_sum hbad
    _ = (F.natDegree : ℝ) * (X*(∑ p ∈ u, ((p.val : ℝ)^2)⁻¹) + u.card) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]; simp
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      gcongr
      · exact inverseSquareTail u hZ hlarge

/-- The small-prime sieve uses `Z = floor(log X / 10)`. The number of
discarded prime moduli uses `Chebyshev.eventually_primeCounting_le` with
parameter one, and their reciprocal-square sum uses `inverseSquareTail`. -/
theorem smallPrimeSieve (F : IntPoly) (hs : (rationalPolynomial F).Separable) : SieveEstimate F := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (goodPrimeRoots F hs)
  let d : ℝ := F.natDegree
  let b : ℝ := Real.log 4 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨1 + d*(40+b), by positivity, ?_⟩
  have hpower := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 3/5)).bound zero_lt_one
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (20*((M:ℝ)+1)),
    Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one, hpower] with X hX hlog hpi hpower
  let Z := ⌊Real.log X / 10⌋₊
  have hx := zero_lt_one.trans hX
  have hlogpos := Real.log_pos hX
  have hzle : (Z:ℝ) ≤ Real.log X / 10 := Nat.floor_le (by positivity)
  have hfloor := Nat.lt_floor_add_one (Real.log X / 10)
  change Real.log X/10 < (Z:ℝ)+1 at hfloor
  have hzlow : Real.log X ≤ 20*(Z:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hzpos : 0 < (Z:ℝ) := by linarith
  have hz : 0 < Z := by exact_mod_cast hzpos
  have hle : Z ≤ ⌊X⌋₊ := Nat.le_floor (by linarith [Real.log_le_sub_one_of_pos hx] : (Z:ℝ) ≤ X)
  have hgood (p : Nat.Primes) (hp : Z < p.val) : rootCount F (p.val^2) ≤ F.natDegree := by
    have hm : (M:ℝ) ≤ (Z:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    obtain ⟨hlift,hroots⟩ := hM p.val ((by exact_mod_cast hm : M ≤ Z).trans hp.le) p.property
    exact hlift.trans_le hroots
  let A : ℝ := (sieveSurvivors F X (sievePrimes Z)).card
  let D := ∏ p ∈ sievePrimes Z, localFactor F p
  have hCRT : |A-X*D| ≤ X^(2/5 : ℝ) := by
    have h := finiteSieveCRT F (sievePrimes Z) X hx.le
    dsimp only at h
    rw [← sieveSurvivors_set F X hx.le, Set.ncard_coe_finset] at h
    exact h.trans (sievePeriodBound hx hzle)
  have herr := truncatedDensityError F hs hz hgood
  have hmid := mediumPrimeSieveError F hx.le hz hle hgood
  have hscale : X / Z ≤ 20 * (X / Real.log X) := by
    rw [div_le_iff₀ hzpos]
    calc
      _ ≤ (20*(Z:ℝ)/Real.log X)*X := le_mul_of_one_le_left hx.le ((one_le_div hlogpos).mpr hzlow)
      _ = _ := by ring
  have hterm : X^(2/5 : ℝ) ≤ X/Real.log X := by
    rw [le_div_iff₀ hlogpos]
    simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_pos hlogpos, abs_of_pos (Real.rpow_pos_of_pos hx _), one_mul] at hpower
    calc
      _ ≤ X^(2/5 : ℝ)*X^(3/5 : ℝ) := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = X := by rw [← Real.rpow_add hx]; norm_num
  have hdens : |X*D-X*density F| ≤ d * (20*(X/Real.log X)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hx]
    calc
      _ ≤ X*(d/Z) := mul_le_mul_of_nonneg_left herr hx.le
      _ = d*(X/Z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale hd
  have hmid' : |(smallSieveCount F X : ℝ)-A| ≤ d*((20+b)*(X/Real.log X)) := by
    rw [abs_sub_comm]
    apply hmid.trans
    apply mul_le_mul_of_nonneg_left _ hd
    calc
      _ ≤ 20*(X/Real.log X) + b*X/Real.log X := add_le_add hscale hpi
      _ = _ := by ring
  calc
    _ = |(smallSieveCount F X : ℝ)-A+(A-X*D)+(X*D-X*density F)| := by congr 1; ring
    _ ≤ |(smallSieveCount F X : ℝ)-A| + |A-X*D| + |X*D-X*density F| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := (add_le_add (add_le_add hmid' (hCRT.trans hterm)) hdens).trans_eq (by ring)
end

/-- Any power saving for the distinct inputs absorbs the logarithmic factor. -/
theorem inputLogBound_of_power (F : IntPoly) {a k : ℝ} (ha : a < 1) (C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ X : ℝ in atTop, (largeSquareInputs F X : ℝ) ≤ C * X ^ a) : InputLogBound F k := by
  refine ⟨C,hC,?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop k (sub_pos.mpr ha)).bound zero_lt_one
  filter_upwards [h,hlog,eventually_gt_atTop (1:ℝ)] with X hX hl hx
  have hpos := Real.log_pos hx
  have hp := zero_lt_one.trans hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos (Real.rpow_pos_of_pos hp _), one_mul] at hl
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  calc
    _ ≤ (C*X^a) * X^(1-a) := mul_le_mul hX hl (by positivity) (by positivity)
    _ = C*X := by rw [mul_assoc, ← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]

/-- Forgets the prime in each pair and absorbs the power saving into a log saving. -/
theorem inputLogBound_of_pairTail (F : IntPoly) {a k : ℝ} (ha : a < 1) (_hk : 0 < k)
    (ht : TailBound F aboveScale a) : InputLogBound F k := by
  obtain ⟨C,hC,h⟩ := ht
  apply inputLogBound_of_power F ha C hC
  filter_upwards [h] with X hX
  have hcount : largeSquareInputs F X ≤ (divisionPairs F X (aboveScale X)).ncard :=
    Set.ncard_image_le hX.1
  exact ((Nat.cast_le (α := ℝ)).mpr hcount).trans hX.2

section
open Finset
open scoped Classical

theorem squarefreeCount_eq_card (F : IntPoly) {Y : ℝ} (hY : 0 ≤ Y) :
    squarefreeCount F Y = ((Ioc 0 ⌊Y⌋₊).filter fun n : ℕ => Squarefree (F.eval (n : ℤ))).card := by
  rw [squarefreeCount, ← Set.ncard_coe_finset]; congr 1; ext n
  simp [Nat.le_floor_iff hY, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem dyadicSquarefreeError (F : IntPoly) {X : ℝ} (hX : 0 ≤ X) :
    |((squarefreeCount F (2*X) : ℝ) - squarefreeCount F X) - smallSieveCount F X| ≤
      largeSquareInputs F X := by
  classical
  let I := Ioc ⌊X⌋₊ ⌊2*X⌋₊
  let kept := I.filter fun n : ℕ => Squarefree (F.eval (n : ℤ))
  let surv := sieveSurvivors F X (sievePrimes ⌊X⌋₊)
  have hfin : (Prod.fst '' divisionPairs F X (aboveScale X)).Finite := by
    apply (I.finite_toSet).subset
    rintro n ⟨⟨n,p⟩, ⟨hn, hn', _⟩, rfl⟩
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hX).mpr hn, Nat.le_floor hn'⟩
  have hkept : kept ⊆ surv := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h1, fun p _ => (Int.squarefree_iff_prime_sq_not_dvd.mp h2) p.val p.property⟩
  have hbad : (↑(surv \ kept) : Set ℕ) ⊆ Prod.fst '' divisionPairs F X (aboveScale X) := by
    intro n hn
    have hn' := mem_sdiff.mp hn
    obtain ⟨hi, hp⟩ := mem_filter.mp hn'.1
    have hnonsq : ¬Squarefree (F.eval (n:ℤ)) := fun h => hn'.2 (mem_filter.mpr ⟨hi, h⟩)
    rw [Int.squarefree_iff_prime_sq_not_dvd] at hnonsq
    push Not at hnonsq
    obtain ⟨p,hprime,hdiv⟩ := hnonsq
    have hgt : ⌊X⌋₊ < p := lt_of_not_ge (fun h => hp ⟨p,hprime⟩ ((mem_sievePrimes _ _).mpr h) hdiv)
    exact ⟨(n,p), ⟨(Nat.floor_lt hX).mp (mem_Ioc.mp hi).1, (Nat.le_floor_iff (by positivity : 0 ≤ 2*X)).mp (mem_Ioc.mp hi).2,
      hprime,(Nat.floor_lt hX).mp hgt,hdiv⟩,rfl⟩
  have hc : surv.card - kept.card ≤ largeSquareInputs F X := by
    simpa only [Set.ncard_coe_finset, card_sdiff_of_subset hkept, largeSquareInputs] using Set.ncard_le_ncard hbad hfin
  have hsplit : squarefreeCount F X + kept.card = squarefreeCount F (2*X) := by
    rw [squarefreeCount_eq_card F hX, squarefreeCount_eq_card F (by positivity)]
    let P := fun n : ℕ => Squarefree (F.eval (n:ℤ))
    have hd : Disjoint ((Ioc 0 ⌊X⌋₊).filter P) (I.filter P) := by
      refine disjoint_left.mpr fun n h1 h2 => ?_
      exact ((mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h1).1).2)
    change _ + (I.filter P).card = _
    rw [← card_union_of_disjoint hd, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono (by linarith : X ≤ 2*X))]
  have hsplit' := congrArg (Nat.cast (R := ℝ)) hsplit
  push_cast at hsplit'
  rw [← hsplit', add_sub_cancel_left, smallSieve_eq_card F hX, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card hkept))]
  rw [← Nat.cast_sub (card_le_card hkept)]
  exact_mod_cast hc

/-- Sum dyadic increments. For X ≥ 4 the logarithm changes by a factor ≤ 3/2
from X to 2X, leaving room to sum all earlier intervals with one constant. -/
theorem dyadicLogSummation (E : ℝ → ℝ) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hglobal : ∃ B : ℝ, 0 ≤ B ∧ ∀ Y, 2 ≤ Y → |E Y| ≤ B*Y)
    (hlocal : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      |E (2*X) - E X| ≤ K*X/(Real.log X)^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y, 2 ≤ Y → |E Y| ≤ C*Y/(Real.log Y)^k := by
  obtain ⟨B,hB,hall⟩ := hglobal
  obtain ⟨K,hK,hloc⟩ := hlocal
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hloc
  let T := max 4 T₀
  have hT : 4 ≤ T := le_max_left ..
  let C := max (3*K) (B*(Real.log (2*T))^k)
  have hCK : 3*K ≤ C := le_max_left ..
  have hCB : B*(Real.log (2*T))^k ≤ C := le_max_right ..
  refine ⟨C, (by linarith), fun Y hY => ?_⟩
  suffices ∀ n : ℕ, ∀ Y : ℝ, ⌊Y⌋₊ = n → 2 ≤ Y → |E Y| ≤ C*Y/(Real.log Y)^k by
    exact this _ Y rfl hY
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hn hY
    have hYpos : 0 < Y := by linarith
    have hlogY := Real.log_pos (by linarith : 1 < Y)
    by_cases hsmall : Y ≤ 2*T
    · rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogY _)]
      have hlog := Real.rpow_le_rpow hlogY.le (Real.log_le_log hYpos hsmall) hk
      calc
        _ ≤ (B*Y) * (Real.log (2*T))^k := mul_le_mul (hall _ hY) hlog (by positivity) (by positivity)
        _ = (B*(Real.log (2*T))^k) * Y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCB hYpos.le
    · let X := Y/2
      have hdouble : 2*X = Y := by dsimp [X]; ring
      have hTX : T ≤ X := by dsimp [X]; linarith
      have h4 : 4 ≤ X := hT.trans hTX
      have hx : 0 < X := by linarith
      have hlogX := Real.log_pos (by linarith : 1 < X)
      have hlt : ⌊X⌋₊ < n := by
        rw [← hn]
        apply Nat.succ_le_iff.mp
        apply Nat.le_floor
        push_cast
        linarith [Nat.floor_le hx.le]
      have hprevious := ih _ hlt X rfl (by linarith)
      have hinc := hT₀ X ((le_max_right _ _).trans hTX)
      have hlog : Real.log Y ≤ (3/2)*Real.log X := by
        have htwo := Real.log_le_log (by norm_num : (0:ℝ)< 2^2) (by norm_num; exact h4 : (2:ℝ)^2 ≤ X)
        rw [Real.log_pow] at htwo
        rw [← hdouble, Real.log_mul (by norm_num) hx.ne']
        push_cast at htwo
        linarith
      have hratio : (Real.log Y)^k ≤ (3/2)*(Real.log X)^k := calc
        _ ≤ ((3/2)*Real.log X)^k := Real.rpow_le_rpow hlogY.le hlog hk
        _ = (3/2:ℝ)^k * (Real.log X)^k := Real.mul_rpow (by norm_num) hlogX.le
        _ ≤ _ := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3/2:ℝ)) hk'
      rw [hdouble] at hinc
      have hcount : |E Y| ≤ ((C+K)*X)/(Real.log X)^k := calc
        _ ≤ |E Y-E X| + |E X| := by simpa using abs_add_le (E Y - E X) (E X)
        _ ≤ _ := (add_le_add hinc hprevious).trans_eq (by ring)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogY _)]
      calc
        _ ≤ (((C+K)*X)/(Real.log X)^k)*((3/2)*(Real.log X)^k) :=
          mul_le_mul hcount hratio (by positivity) (div_nonneg (mul_nonneg (add_nonneg (by linarith) hK.le) hx.le) (Real.rpow_nonneg hlogX.le _))
        _ = ((C+K)*(3/2))*X := by field_simp
        _ ≤ (2*C)*X := mul_le_mul_of_nonneg_right (by linarith) hx.le
        _ = _ := by rw [← hdouble]; ring

/-- Dyadic summation combines the sieve bound with a tail estimate for distinct inputs. -/
theorem density_of_sieve_and_input_tail (F : IntPoly) {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1)
    (hs : SieveEstimate F) (ht : InputLogBound F k) : DensityEstimate F k := by
  let E (Y : ℝ) := (squarefreeCount F Y : ℝ) - density F * Y
  apply dyadicLogSummation E hk.le hk'
  · refine ⟨1+|density F|, by positivity, ?_⟩
    intro Y hY
    have hY' : 0 ≤ Y := by linarith
    have hc : (squarefreeCount F Y : ℝ) ≤ Y := by
      rw [squarefreeCount_eq_card F hY']
      exact (Nat.cast_le.mpr ((card_filter_le ..).trans_eq (by simp))).trans (Nat.floor_le hY')
    calc
      _ ≤ |(squarefreeCount F Y : ℝ)| + |density F*Y| := abs_sub ..
      _ ≤ _ := by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg hY']; linarith
  · obtain ⟨A,hA,hsa⟩ := hs
    obtain ⟨B,hB,htb⟩ := ht
    refine ⟨A+B, by positivity, ?_⟩
    filter_upwards [hsa, htb, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0:ℝ)]
      with X h1 h2 hlog hX
    have hpow : (Real.log X)^k ≤ Real.log X := by simpa using Real.rpow_le_rpow_of_exponent_le hlog hk'
    have h1' := h1.trans (div_le_div_of_nonneg_left (mul_pos hA hX).le (Real.rpow_pos_of_pos (by linarith) _) hpow)
    have hdiff := (dyadicSquarefreeError F hX.le).trans h2
    have heq : E (2*X)-E X = (((squarefreeCount F (2*X) : ℝ)-squarefreeCount F X) - smallSieveCount F X) +
      ((smallSieveCount F X : ℝ)-density F*X) := by dsimp [E]; ring
    rw [heq]
    exact (abs_add_le ..).trans ((add_le_add hdiff h1').trans_eq (by ring))
end

/-- Specialize TauCeti's `IsCyclic.natCard_pow_eq` to fifth powers in the
unit group modulo a prime. -/
theorem unitFifthRootCount (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) :
    Nat.card {u : (ZMod p)ˣ // u ^ 5 = a} =
      if a ^ (Nat.card (ZMod p)ˣ / (Nat.card (ZMod p)ˣ).gcd 5) = 1
      then (Nat.card (ZMod p)ˣ).gcd 5 else 0 :=
  IsCyclic.natCard_pow_eq 5 a

theorem binomial_roots_25 (c : ℤ) :
    rootCount (binomial c) 25 = if c % 25 ∈ ([0, 1, 24, 7, 18] : List ℤ) then 5 else 0 := by
  let k : Fin 25 := ⟨(c % 25).toNat, by omega⟩
  have hk : ((k.val : ℕ) : ℤ) = c % 25 := by dsimp [k]; omega
  have table : ∀ i : Fin 25, ((Finset.range 25).filter fun r : ℕ =>
      (25 : ℤ) ∣ (r : ℤ)^5 + i.val).card =
      if (i.val : ℤ) ∈ ([0, 1, 24, 7, 18] : List ℤ) then 5 else 0 := by decide
  rw [← hk, ← table k]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro r _
  simp only [binomial, eval_add, eval_pow, eval_X, eval_C, Nat.cast_ofNat, hk]
  omega

theorem binomial_roots_singular (c : ℤ) (p : ℕ) (hp : p.Prime) (_h5 : p ≠ 5) (hc : (p : ℤ) ∣ c) :
    rootCount (binomial c) (p^2) = if (p : ℤ)^2 ∣ c then p else 0 := by
  have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have key (r : ℕ) : ((p : ℤ)^2 ∣ (r : ℤ)^5 + c) ↔ p ∣ r ∧ (p : ℤ)^2 ∣ c := by
    have fifth (hr : p ∣ r) : (p : ℤ)^2 ∣ (r : ℤ)^5 :=
      (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hr) 2).trans (pow_dvd_pow _ (by decide : 2 ≤ 5))
    constructor
    · intro h
      have hsum := (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans h
      have hr := prime.dvd_of_dvd_pow ((dvd_add_left hc).mp hsum)
      have hnat := Int.natCast_dvd_natCast.mp hr
      exact ⟨hnat, (dvd_add_right (fifth hnat)).mp h⟩
    · rintro ⟨hr, hpc⟩
      exact dvd_add (fifth hr) hpc
  simp only [rootCount, binomial, eval_add, eval_pow, eval_X, eval_C, Nat.cast_pow, key]
  split_ifs with hpc
  · simp only [hpc, and_true]
    conv_rhs => rw [← Finset.card_range p]
    symm
    apply Finset.card_bij (fun k _ => p*k)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        simpa [sq] using Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hp.pos), dvd_mul_right _ _⟩
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left hp.pos hxy
    · intro r hr
      obtain ⟨hr, k, rfl⟩ := Finset.mem_filter.mp hr
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (by simpa [sq] using Finset.mem_range.mp hr)), rfl⟩
  · simp [hpc]

theorem binomial_roots_good (c : ℤ) (p : ℕ) (hp : p.Prime) (h : ¬ (p : ℤ) ∣ 5*c) :
    rootCount (binomial c) (p^2) =
      let g := Nat.gcd 5 (p-1)
      if (-c : ZMod p)^((p-1)/g) = 1 then g else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : (-c : ZMod p) ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using (fun hc : (p : ℤ) ∣ c => h (dvd_mul_of_dvd_right hc 5))
  have hcop : Nat.Coprime 5 p := hp.coprime_iff_not_dvd.mpr (fun hd => h (dvd_mul_of_dvd_left
    (by exact_mod_cast hd : (p : ℤ) ∣ 5) c)) |>.symm
  let a : (ZMod p)ˣ := Units.mk0 _ hc
  have e : {x : ZMod p // x^5 = (-c : ZMod p)} ≃ {u : (ZMod p)ˣ // u^5 = a} :=
    { toFun := fun ⟨x,hx⟩ =>
        ⟨Units.mk0 x (fun hz => hc (by simpa [hz] using hx.symm)), Units.ext hx⟩
      invFun := fun ⟨u,hu⟩ => ⟨u, congrArg Units.val hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  rw [rootCount_eq_natCard]
  have hroot (x : ZMod (p^2)) : aeval x (binomial c) = 0 ↔ x^5 = ((-c : ℤ) : ZMod (p^2)) := by
    simp [binomial, eq_neg_iff_add_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hroot),
    ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots hcop (by decide : 2 ≠ 0) (by simpa using hc),
    Int.cast_neg, Nat.card_congr e, unitFifthRootCount]
  have hcard : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  simp only [hcard, Nat.gcd_comm (p-1) 5]
  congr 1
  exact propext Units.ext_iff

/-- Local root counts for the quintic binomial, including the two singular prime cases. -/
theorem binomial_local_roots (c : ℤ) (p : ℕ) (hp : p.Prime) :
    rootCount (binomial c) (p ^ 2) =
    if p = 5 then
      if c % 25 ∈ ([0, 1, 24, 7, 18] : List ℤ) then 5 else 0
    else if (p : ℤ) ∣ c then
      if (p : ℤ) ^ 2 ∣ c then p else 0
    else
      let g := Nat.gcd 5 (p - 1)
      if (-c : ZMod p) ^ ((p - 1) / g) = 1 then g else 0 := by
  by_cases h5 : p = 5
  · subst p
    simpa using binomial_roots_25 c
  by_cases hc : (p : ℤ) ∣ c
  · simpa [h5, hc] using binomial_roots_singular c p hp h5 hc
  have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hf : ¬ (p : ℤ) ∣ 5 := by
    intro hd
    have hnat : p ∣ 5 := by exact_mod_cast hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hnat)
  simpa [h5, hc] using binomial_roots_good c p hp (fun h => (prime.dvd_mul.mp h).elim hf hc)

end
end SquareFreeQuintic
