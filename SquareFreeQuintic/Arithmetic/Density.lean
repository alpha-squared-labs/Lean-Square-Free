/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Binomial.BinomialProductCertificate
public import SquareFreeQuintic.Arithmetic.Binomial.BinomialProductTail
public import SquareFreeQuintic.Arithmetic.LargePrimeTail
import SquareFreeQuintic.Arithmetic.NumberFields.NumberField
public import Mathlib.FieldTheory.PolynomialGaloisGroup
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.Main
import TauCeti.FieldTheory.GaloisGroups.Reduction
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.Tactic.ComputeDegree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.ScaleRoots

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter
noncomputable section

/-- Squarefree density, `O(Y/log Y)` error and the fixed prime-square obstruction. -/
theorem quintic_density (F : IntPoly) (hF : IrreducibleQuintic F) :
    DensityEstimate F 1 ∧ (0 < density F ↔ ¬ fixedPrimeSquare F) ∧
    (fixedPrimeSquare F → ∀ Y : ℝ, squarefreeCount F Y = 0) := by
  have hs := Irreducible.separable hF.2
  have ht := inputLogBound_of_pairTail F (by norm_num : (0.99997:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) (quintic_large_prime_tail F hF).total
  exact ⟨density_of_sieve_and_input_tail F zero_lt_one le_rfl (smallPrimeSieve F hs) ht,
    localProduct_pos_iff F hs, count_zero_of_obstruction F⟩

/-- Specialize `Polynomial.X_pow_sub_X_sub_one_irreducible_rat` to degree
five, and use TauCeti's surjectivity of the Galois action for this one
polynomial to identify its Galois group with `Equiv.Perm (Fin 5)`. -/
theorem selmerQuinticExample :
    let F : IntPoly := X^5 - X - 1
    IrreducibleQuintic F ∧ Nonempty ((rationalPolynomial F).Gal ≃* Equiv.Perm (Fin 5)) ∧
      ¬ fixedPrimeSquare F := by
  classical
  let F : IntPoly := X^5 - X - 1
  let f := rationalPolynomial F
  have hd : F.natDegree = 5 := by dsimp [F]; rw [sub_sub]; compute_degree!
  have hq : f = (X^5 - X - 1 : ℚ[X]) := by simp [f,F,rationalPolynomial]
  have hi : Irreducible f := hq ▸ X_pow_sub_X_sub_one_irreducible_rat (by decide : 5 ≠ 1)
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
  have hcard : Fintype.card (f.rootSet ℂ) = 5 := by
    rw [card_rootSet_eq_natDegree hi.separable hsplit]
    exact (F.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))).trans hd
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨hd,hi⟩, ⟨(MulEquiv.ofBijective (Gal.galActionHom f ℂ)
    ⟨Gal.galActionHom_injective f ℂ, TauCeti.surjective_galActionHom_X_pow_five_sub_X_sub_one⟩).trans
    e.permCongrHom⟩, ?_⟩
  rintro ⟨p,hp,h⟩
  have hneg : (p : ℤ)^2 ∣ -1 := by simpa [F] using h 0
  have hnat := Int.natAbs_dvd_natAbs.mpr hneg
  exact hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using hnat))

/-- The quintic X^5 − X − 1 has Galois group S₅ and positive squarefree density with logarithmic error. -/
theorem nonBinomialExample :
    let F : IntPoly := X^5 - X - 1
    IrreducibleQuintic F ∧ Nonempty ((rationalPolynomial F).Gal ≃* Equiv.Perm (Fin 5)) ∧
      ¬ fixedPrimeSquare F ∧ 0 < density F ∧ DensityEstimate F 1 := by
  obtain ⟨hir,hgal,hlocal⟩ := selmerQuinticExample
  obtain ⟨hcount,hpos,_⟩ := quintic_density _ hir
  exact ⟨hir,hgal,hlocal,hpos.mpr hlocal,hcount⟩

/-- The integer-scale dyadic count of inputs with a prime-power divisor, specialized to prime squares. -/
def natLargeSquareInputs (F : IntPoly) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc N (2*N)).filter fun n : ℕ =>
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (p : ℤ)^2 ∣ F.eval (n : ℤ)

/-- For N = floor X the right endpoint can contribute one more integer. -/
theorem largeSquareInputs_floor_le (F : IntPoly) {X : ℝ} (hx : 0 ≤ X) :
    largeSquareInputs F X ≤ (natLargeSquareInputs F ⌊X⌋₊).card + 1 := by
  classical
  let N := ⌊X⌋₊
  let s := natLargeSquareInputs F N
  have hsub : Prod.fst '' divisionPairs F X (aboveScale X) ⊆ (insert (2*N+1) s : Finset ℕ) := by
    rintro _ ⟨⟨n,p⟩,⟨hn,h2,hp,hxp,hd⟩,rfl⟩
    have hnN : N < n := (Nat.floor_lt hx).mpr hn
    have hpN : N < p := (Nat.floor_lt hx).mpr hxp
    have hu : (n : ℝ) < 2*((N:ℝ)+1) := by linarith [Nat.lt_floor_add_one X]
    have hu' : n < 2*(N+1) := by exact_mod_cast hu
    by_cases h : n = 2*N+1
    · exact Finset.mem_insert.mpr (.inl h)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hnN,by omega⟩,p,hp,hpN,hd⟩))
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).le.trans (Finset.card_insert_le ..))

/-- For p > |a| a nonzero signed content does not change the square-divisibility test. -/
theorem largeSquareInputs_content (a : ℤ) (ha : a ≠ 0) (G : IntPoly) :
    ∀ᶠ X : ℝ in atTop, largeSquareInputs (C a * G) X = largeSquareInputs G X := by
  filter_upwards [eventually_ge_atTop (a.natAbs : ℝ)] with X hX
  suffices h : divisionPairs (C a * G) X (aboveScale X) = divisionPairs G X (aboveScale X) by
    simp only [largeSquareInputs,h]
  ext ⟨n,p⟩
  simp only [divisionPairs, Set.mem_ofPred_eq, eval_mul, eval_C]
  apply and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hp => and_congr_right fun hxp => ?_
  have hpbig : a.natAbs < p := by exact_mod_cast hX.trans_lt hxp
  have hcop : IsCoprime (p : ℤ) a := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa using hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ha) hpbig))
  exact ⟨hcop.pow_left.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h a⟩

/-- The degree-four, square-divisor case of the large-prime estimate of
OpenAI Math, with the fixed saving `3/1000` supplied by `quartic_dyadic_tail`.
It counts distinct inputs at natural-number scales for a primitive quartic
with positive leading coefficient. -/
theorem quartic_primitive_nat_tail (G : IntPoly) (hG : G.IsPrimitive)
    (hi : Irreducible (rationalPolynomial G)) (hp : 0 < G.leadingCoeff) (hd : G.natDegree = 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((natLargeSquareInputs G N).card : ℝ) ≤ C * (N : ℝ)^(1-3/1000 : ℝ) := by
  have ht := OAI.QuarticPowerFree.quartic_dyadic_tail G hG hi hp hd
  rw [show G.natDegree-2 = 2 by omega] at ht
  exact ht

/-- Transfer the primitive positive-leading quartic estimate
to real intervals and arbitrary signed content. -/
theorem quartic_tail_transfer (F : IntPoly) (hd : F.natDegree = 4)
    (hi : Irreducible (rationalPolynomial F))
    (tail : ∀ G : IntPoly, G.IsPrimitive → Irreducible (rationalPolynomial G) →
      0 < G.leadingCoeff → G.natDegree = 4 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ((natLargeSquareInputs G N).card : ℝ) ≤ C * (N : ℝ)^(1-3/1000 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (largeSquareInputs F X : ℝ) ≤ C * X^(1-3/1000 : ℝ) := by
  have hF : F ≠ 0 := fun h => by simp [h] at hd
  have hc : F.content ≠ 0 := content_eq_zero_iff.not.mpr hF
  have hscale := congrArg (Polynomial.map (Int.castRingHom ℚ)) F.eq_C_content_mul_primPart
  simp only [Polynomial.map_mul, Polynomial.map_C] at hscale
  have hq : Irreducible (rationalPolynomial F.primPart) :=
    (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc)))).mp (hscale ▸ hi)
  have hn : ∃ (a : ℤ) (G : IntPoly), a ≠ 0 ∧ F = C a * G ∧ G.IsPrimitive ∧
      Irreducible (rationalPolynomial G) ∧ 0 < G.leadingCoeff ∧ G.natDegree = 4 := by
    by_cases hp : 0 < F.primPart.leadingCoeff
    · exact ⟨_,_,hc,F.eq_C_content_mul_primPart,F.isPrimitive_primPart,hq,hp,F.natDegree_primPart.trans hd⟩
    · refine ⟨-F.content,-F.primPart, neg_ne_zero.mpr hc, by simpa using F.eq_C_content_mul_primPart,
        isPrimitive_of_dvd F.isPrimitive_primPart (by simp), ?_, ?_, by simp [F.natDegree_primPart,hd]⟩
      · simpa [rationalPolynomial] using (Associated.neg_left (Associated.refl (rationalPolynomial F.primPart))).irreducible_iff.mpr hq
      · simp only [leadingCoeff_neg, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt hp) (leadingCoeff_ne_zero.mpr F.primPart_ne_zero)
  obtain ⟨a,G,ha,he,hG,hir,hpos,hdeg⟩ := hn
  obtain ⟨C,hC,h⟩ := tail G hG hir hpos hdeg
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M : ℝ),eventually_ge_atTop (1 : ℝ),
    largeSquareInputs_content a ha G] with X hMX hx hcontent
  have hp : 0 ≤ (1-3/1000 : ℝ) := by norm_num
  have hbase := hM ⌊X⌋₊ (Nat.le_floor hMX)
  have hcount := largeSquareInputs_floor_le G (zero_le_one.trans hx)
  rw [he,hcontent]
  calc
    _ ≤ ((natLargeSquareInputs G ⌊X⌋₊).card : ℝ) + 1 := by exact_mod_cast hcount
    _ ≤ C * X^(1-3/1000 : ℝ) + X^(1-3/1000 : ℝ) := add_le_add (hbase.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.floor_le (zero_le_one.trans hx)) hp) hC.le))
      (Real.one_le_rpow hx hp)
    _ = _ := by ring

/-- The quartic tail bound for distinct inputs. The primitive integer-scale
estimate transfers to real scales and to quartics of arbitrary signed content. -/
theorem quartic_input_tail (F : IntPoly) (hd : F.natDegree = 4)
    (hi : Irreducible (rationalPolynomial F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      (largeSquareInputs F X : ℝ) ≤ C * X ^ (1 - δ) := by
  exact ⟨3/1000, by norm_num, quartic_tail_transfer F hd hi quartic_primitive_nat_tail⟩

/-- Apply the prime-exponent binomial criterion over ℚ at exponent five.
The denominator of a rational fifth root of an integer is one. -/
theorem binomial_irreducible_iff (c : ℤ) (hc : c ≠ 0) :
    Irreducible (rationalPolynomial (binomial c)) ↔ ¬ ∃ a : ℤ, c = -(a ^ 5) := by
  have eqn : rationalPolynomial (binomial c) = X^5 - C (-(c : ℚ)) := by
    simp [rationalPolynomial, binomial]
  rw [eqn, irreducible_X_pow_sub_C_iff_of_prime (by decide : Nat.Prime 5)]
  constructor
  · rintro h ⟨a, rfl⟩
    exact h (a : ℚ) (by simp)
  · intro h x hx
    have hden := congrArg Rat.den hx
    have h1 : x.den = 1 := by simpa [Rat.den_pow] using hden
    apply h
    refine ⟨x.num, ?_⟩
    rw [← Rat.intCast_num_of_den_eq_one h1] at hx
    have hx' : (c : ℚ) = -(x.num : ℚ)^5 := by linarith
    exact_mod_cast hx'

/-- The separability input in both cases. -/
theorem binomial_separable (c : ℤ) (hc : c ≠ 0) : (rationalPolynomial (binomial c)).Separable := by
  simpa [rationalPolynomial, binomial] using
    (separable_X_pow_sub_C (n := 5) (-(c : ℚ)) (by norm_num) (by exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hc)))

/-- The values at 0 and 1 differ by one, for every c. -/
theorem binomial_no_obstruction (c : ℤ) : ¬ fixedPrimeSquare (binomial c) := by
  rintro ⟨p,hp,h⟩
  have hd := dvd_sub (h 1) (h 0)
  have hone : (p : ℤ)^2 ∣ 1 := by simpa [binomial] using hd
  have hpn : p ^ 2 ∣ 1 := by exact_mod_cast hone
  exact hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hpn)

theorem binomial_density_pos (c : ℤ) (hc : c ≠ 0) : 0 < density (binomial c) :=
  (localProduct_pos_iff _ (binomial_separable c hc)).mpr (binomial_no_obstruction c)

def quarticComplement (a : ℤ) : IntPoly :=
  X^4 + C a * X^3 + C (a^2) * X^2 + C (a^3) * X + C (a^4)

/-- The quartic complement is the fifth cyclotomic polynomial over ℚ
with its roots scaled by the nonzero integer a. -/
theorem binomial_split (a : ℤ) (ha : a ≠ 0) :
    binomial (-(a^5)) = (X - C a)*quarticComplement a ∧
    Irreducible (rationalPolynomial (quarticComplement a)) ∧
    (quarticComplement a).eval a = 5*a^4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [binomial, quarticComplement]
    ring
  · have hunit := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)
    have heq : rationalPolynomial (quarticComplement a) = (cyclotomic 5 ℚ).scaleRoots (a : ℚ) := by
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      apply Polynomial.funext
      intro x
      obtain ⟨y,rfl⟩ : ∃ y : ℚ, x = (a : ℚ)*y := ⟨x / a, by field_simp⟩
      rw [scaleRoots_eval_mul, natDegree_cyclotomic, cyclotomic_prime]
      simp [rationalPolynomial, quarticComplement, Finset.sum_range_succ, Nat.totient_prime (by decide : Nat.Prime 5)]
      ring
    rw [heq]
    exact (cyclotomic.irreducible_rat (by decide : 0 < 5)).scaleRoots hunit
  · simp [quarticComplement]
    ring

/-- The linear factor has positive size less than p², and the two
factors have no common root away from the divisors of 5a. -/

theorem binomialSplit_largeInputs (a : ℤ) (ha : a ≠ 0) :
    ∀ᶠ X : ℝ in atTop, largeSquareInputs (binomial (-(a^5))) X = largeSquareInputs (quarticComplement a) X := by
  obtain ⟨hprod,_,heval⟩ := binomial_split a ha
  let D := (5*a^4).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
  filter_upwards [eventually_gt_atTop (a.natAbs:ℝ),eventually_gt_atTop (D:ℝ),eventually_gt_atTop (3:ℝ)] with X hA hcut hX
  suffices h : divisionPairs (binomial (-(a^5))) X (aboveScale X) = divisionPairs (quarticComplement a) X (aboveScale X) by
    simp only [largeSquareInputs,h]
  ext ⟨n,p⟩
  simp only [divisionPairs,Set.mem_ofPred_eq, aboveScale, hprod,eval_mul,eval_sub,eval_X,eval_C]
  apply and_congr_right (fun hn => and_congr_right (fun hn' => and_congr_right (fun hp => and_congr_right (fun hxp => ?_))))
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have notBoth (hlin : (p:ℤ) ∣ (n:ℤ)-a) : ¬(p:ℤ) ∣ (quarticComplement a).eval (n:ℤ) := by
    intro hQ
    have hdiff := hlin.trans (sub_dvd_eval_sub (n:ℤ) a (quarticComplement a))
    have hdiv : (p:ℤ) ∣ 5*a^4 := by rw [← heval]; simpa using dvd_sub hQ hdiff
    exact (Nat.not_dvd_of_pos_of_lt hD (by exact_mod_cast hcut.trans hxp)) (by simpa [D] using Int.natAbs_dvd_natAbs.mpr hdiv)
  have hlinSq : ¬(p:ℤ)^2 ∣ (n:ℤ)-a := by
    have hnum : (a.natAbs : ℤ) < n := by exact_mod_cast hA.trans hn
    have hap : a.natAbs < p := by exact_mod_cast hA.trans hxp
    have hnp : (n:ℝ) < 2*p := hn'.trans_lt (by linarith)
    have hp3 : (3:ℤ) ≤ p := by exact_mod_cast (hX.trans hxp).le
    have hlt : (n:ℤ)-a < (p:ℤ)^2 := by
      have habs : -a ≤ (a.natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
      have hm : (n:ℤ) < 2*p := by exact_mod_cast hnp
      have hpa : (a.natAbs:ℤ) < p := by exact_mod_cast hap
      nlinarith [mul_nonneg (sub_nonneg.mpr hp3) (Int.natCast_nonneg p)]
    have hpos : 0 < (n:ℤ)-a := by rw [Int.natCast_natAbs] at hnum; linarith [le_abs_self a]
    intro hd
    exact hlt.not_ge (Int.le_of_dvd hpos hd)
  refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right h _⟩
  by_cases hl : (p:ℤ) ∣ (n:ℤ)-a
  · exact (hlinSq (prime.pow_dvd_of_dvd_mul_right 2 (notBoth hl) h)).elim
  · exact prime.pow_dvd_of_dvd_mul_left 2 hl h

/-- The reducible branch follows from the quartic tail. -/
theorem split_binomial_density (a : ℤ) (ha : a ≠ 0) :
    DensityEstimate (binomial (-(a^5))) 1 ∧ 0 < density (binomial (-(a^5))) := by
  have hc : -(a^5) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ ha)
  refine ⟨?_,binomial_density_pos _ hc⟩
  have hd : (quarticComplement a).natDegree = 4 := by unfold quarticComplement; compute_degree <;> norm_num
  obtain ⟨δ,hδ,C,hC,hQ⟩ := quartic_input_tail _ hd (binomial_split a ha).2.1
  apply density_of_sieve_and_input_tail _ zero_lt_one le_rfl (smallPrimeSieve _ (binomial_separable _ hc))
  apply inputLogBound_of_power _ (by linarith : 1-δ < 1) C hC
  filter_upwards [binomialSplit_largeInputs a ha,hQ] with X heq hb
  simpa only [heq] using hb

/-- Positive squarefree density with logarithmic error for `X^5 + c`, `c ≠ 0`. -/
theorem binomial_density (c : ℤ) (hc : c ≠ 0) :
    DensityEstimate (binomial c) 1 ∧ 0 < density (binomial c) := by
  by_cases hi : Irreducible (rationalPolynomial (binomial c))
  · exact ⟨(quintic_density _ ⟨by rw [binomial, natDegree_add_C, natDegree_X_pow],hi⟩).1,
      binomial_density_pos c hc⟩
  · obtain ⟨a, rfl⟩ := Classical.not_not.mp (mt (binomial_irreducible_iff c hc).mpr hi)
    exact split_binomial_density a (by rintro rfl; simp at hc)

theorem binomial_zero (n : ℕ) (hn : 1 ≤ n) :
    Squarefree ((binomial 0).eval (n : ℤ)) ↔ n = 1 := by
  simp only [binomial, eval_add, eval_pow, eval_X, eval_C, add_zero]
  constructor
  · intro h
    have hu := h (n : ℤ) (by rw [← sq]; exact pow_dvd_pow _ (by decide : 2 ≤ 5))
    simpa [Int.isUnit_iff_natAbs_eq] using hu
  · rintro rfl
    simp

/-- Numerical enclosure including the infinite tail. -/
theorem binomial_two_enclosure :
    0.853156078851570 ≤ density (binomial 2) ∧ density (binomial 2) ≤ 0.853156761381758 := by
  let P := ∏ n ∈ Finset.range 1000000, binomialTwoFactor n
  have partialBounds : 0.8531567613817576854 ≤ P ∧ P ≤ 0.8531567613817576856 := binomialTwoPartialProduct
  have tailBounds := binomialTwoTailEnclosure (binomial_separable 2 (by decide))
  change P*(1-binomialTwoTailBound) ≤ _ ∧ _ ≤ P at tailBounds
  have arithmetic : 0 ≤ 1-binomialTwoTailBound ∧
      0.853156078851570 ≤ 0.8531567613817576854 * (1-binomialTwoTailBound) := by
    norm_num [binomialTwoTailBound,binomialResidueWeight,Finset.sum_range_succ]
  exact ⟨arithmetic.2.trans ((mul_le_mul_of_nonneg_right partialBounds.1 arithmetic.1).trans tailBounds.1),
    tailBounds.2.trans (partialBounds.2.trans (by norm_num))⟩

/-- Away from a fixed finite set of primes, at most one distinct primitive
factor can contribute. The constant content is included in F. -/
theorem goodPrime_product {ι : Type*} [Fintype ι] (g : ι → IntPoly) (c : ℤ) (hc : c ≠ 0)
    (hcop : Pairwise fun i j => IsCoprime (rationalPolynomial (g i)) (rationalPolynomial (g j))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n : ℤ,
      ((p : ℤ) ^ 2 ∣ (C c * ∏ i, g i).eval n) ↔ ∃ i, (p : ℤ) ^ 2 ∣ (g i).eval n := by
  classical
  have separate (i j : ι) : ∀ᶠ p : ℕ in atTop, i ≠ j → ∀ x : ZMod p,
      aeval x (g i) = 0 → aeval x (g j) ≠ 0 := by
    by_cases hij : i = j
    · exact .of_forall (fun _ h => (h hij).elim)
    · exact (eventually_no_common_root _ _ (hcop hij)).mono (fun _ h _ => h)
  filter_upwards [eventually_gt_atTop c.natAbs, eventually_all.mpr (fun i => eventually_all.mpr (separate i))]
    with p hsize hsep
  intro hp n
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpc : ¬(p : ℤ) ∣ c := fun hd => (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) hsize)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  let val := fun i => (g i).eval n
  have hZ (i : ι) : aeval (n : ZMod p) (g i) = 0 ↔ (p : ℤ) ∣ val i := by
    simp [val, aeval_def, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [eval_mul, eval_C, eval_prod]
  constructor
  · intro h
    have hprod := hprime.pow_dvd_of_dvd_mul_left 2 hpc h
    obtain ⟨i,_,hi⟩ := (hprime.dvd_finsetProd_iff val).mp ((dvd_pow_self (p : ℤ) two_ne_zero).trans hprod)
    refine ⟨i, ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ val (Finset.mem_univ i)] at hprod
    apply hprime.pow_dvd_of_dvd_mul_right 2 _ hprod
    intro hd
    obtain ⟨j,hj,hj'⟩ := (hprime.dvd_finsetProd_iff val).mp hd
    exact hsep i j (Finset.ne_of_mem_erase hj).symm n ((hZ i).mpr hi) ((hZ j).mpr hj')
  · rintro ⟨i,hi⟩
    exact dvd_mul_of_dvd_right (hi.trans (Finset.dvd_prod_of_mem val (Finset.mem_univ i))) c

open Finset in
/-- For X < p ≤ P, an input n ≤ 2X is its own representative modulo p². -/
theorem boundedLargePrimeInputs (F : IntPoly) (hs : (rationalPolynomial F).Separable) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ,
      let S := Prod.fst '' divisionPairs F X (fun p => X < (p : ℝ) ∧ (p : ℝ) ≤ P)
      S.Finite ∧ S.ncard ≤ F.natDegree * ⌊P⌋₊.primeCounting := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (goodPrimeRoots F hs)
  filter_upwards [eventually_ge_atTop (M : ℝ)] with X hMX
  intro P S
  let primes := ⌊P⌋₊.primesLE.filter fun p : ℕ => X < (p : ℝ)
  let roots (p : ℕ) := (range (p^2)).filter (fun n : ℕ => (p : ℤ)^2 ∣ F.eval (n : ℤ))
  have hroots {p : ℕ} (h : p ∈ primes) : (roots p).card ≤ F.natDegree := by
    obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp h).1
    have hmp : M ≤ p := by exact_mod_cast hMX.trans (mem_filter.mp h).2.le
    have hr := hM p hmp hp
    simpa [roots,rootCount,Nat.cast_pow] using hr.1.trans_le hr.2
  have subset : S ⊆ (primes.biUnion roots : Finset ℕ) := by
    rintro _ ⟨⟨n,p⟩,⟨hn,hn',hp,⟨hxp,hpP⟩,hd⟩,rfl⟩
    have hnp : (n : ℝ) < 2*p := hn'.trans_lt (by linarith)
    have hrange := (show n < 2*p by exact_mod_cast hnp).trans_le
      (show 2*p ≤ p^2 by simpa [sq] using Nat.mul_le_mul_right p hp.two_le)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpP,hp⟩,hxp⟩,
      mem_filter.mpr ⟨mem_range.mpr hrange,hd⟩⟩
  refine ⟨(finite_toSet _).subset subset,?_⟩
  calc
    S.ncard ≤ (primes.biUnion roots).card := by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard subset
    _ ≤ ∑ p ∈ primes, (roots p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ primes, F.natDegree := sum_le_sum (fun _ h => hroots h)
    _ ≤ _ := by
      simpa [primes,Nat.primesLE_card_eq_primeCounting,mul_comm] using Nat.mul_le_mul_right F.natDegree
        (card_filter_le ⌊P⌋₊.primesLE (fun p => X < (p : ℝ)))

/-- Split the cubic tail at X (log X)^(1/3). -/
theorem cubic_input_tail (F : IntPoly) (hd : F.natDegree = 3)
    (hi : Irreducible (rationalPolynomial F)) :
    InputLogBound F (2/3) := by
  obtain ⟨C,hC,hfar⟩ := cofactorPairTail F 3 (Or.inl rfl) hd hi
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  refine ⟨3*(Real.log 4+1)+2*C,by positivity,?_⟩
  filter_upwards [hfar,boundedLargePrimeInputs F hi.separable, eventually_gt_atTop (1 : ℝ),
    eventually_ge_atTop B,Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hf hn hx hBX hl
  let L := Real.log X
  let U := L^(1/3 : ℝ)
  let V := L^(2/3 : ℝ)
  let P := X*U
  have hx0 := zero_lt_one.trans hx
  have hl0 : 0 < L := Real.log_pos hx
  have hu : 1 ≤ U := Real.one_le_rpow hl (by norm_num)
  have hv : 0 < V := Real.rpow_pos_of_pos hl0 _
  have hXP : X ≤ P := le_mul_of_one_le_right hx0.le hu
  have huv : U*V = L := by
    rw [show U*V = L^(1/3 : ℝ)*L^(2/3 : ℝ) from rfl,← Real.rpow_add hl0]
    norm_num
  have hu2 : U^2 = V := by
    rw [sq,show U*U = L^(1/3 : ℝ)*L^(1/3 : ℝ) from rfl,← Real.rpow_add hl0]
    norm_num [V]
  have hVle : V ≤ X := calc
    _ ≤ L^((1):ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ _ := by rw [Real.rpow_one]; exact Real.log_le_self hx0.le
  have hmul : P/L = X/V := by
    rw [div_eq_div_iff hl0.ne' hv.ne']
    change (X*U)*V = X*L
    rw [mul_assoc,huv]
  have htail : X^3/P^2 = X/V := by
    dsimp only [P]
    rw [mul_pow,hu2]
    field_simp
  let near := Prod.fst '' divisionPairs F X (fun p => X < (p : ℝ) ∧ (p : ℝ) ≤ P)
  let far := divisionPairs F X (fun p => P ≤ (p : ℝ))
  obtain ⟨hfin,hcnt⟩ := hf P hXP
  obtain ⟨hnear,hncnt⟩ := hn P
  have hsub : Prod.fst '' divisionPairs F X (aboveScale X) ⊆ near ∪ (Prod.fst '' far) := by
    rintro _ ⟨⟨n,p⟩,⟨h1,h2,hp,hxp,hdiv⟩,rfl⟩
    rcases le_total (p : ℝ) P with h|h
    · exact Or.inl ⟨(n,p),⟨h1,h2,hp,⟨hxp,h⟩,hdiv⟩,rfl⟩
    · exact Or.inr ⟨(n,p),⟨h1,h2,hp,h,hdiv⟩,rfl⟩
  have hcount : largeSquareInputs F X ≤ near.ncard + far.ncard :=
    ((Set.ncard_le_ncard hsub (hnear.union (hfin.image _))).trans (Set.ncard_union_le ..)).trans
      (Nat.add_le_add_left (Set.ncard_image_le hfin) _)
  have hπ := hB P (hBX.trans hXP)
  have hnearR : (near.ncard : ℝ) ≤ 3*(Real.log 4+1)*(X/V) := calc
    _ ≤ 3*(⌊P⌋₊.primeCounting : ℝ) := by exact_mod_cast (hd ▸ hncnt)
    _ ≤ 3*((Real.log 4+1)*P/Real.log P) := by gcongr
    _ ≤ 3*((Real.log 4+1)*P/L) := by
      gcongr
      exact Real.log_le_log hx0 hXP
    _ = _ := by rw [← hmul]; ring
  rw [htail] at hcnt
  have hone : 1 ≤ X/V := (one_le_div hv).mpr hVle
  have hh : (largeSquareInputs F X : ℝ) ≤ near.ncard + (far.ncard : ℝ) := by exact_mod_cast hcount
  calc
    _ ≤ _ := hh.trans (add_le_add hnearR hcnt)
    _ ≤ (3*(Real.log 4+1)+2*C)*(X/V) := by nlinarith [mul_le_mul_of_nonneg_left hone hC.le]
    _ = _ := by dsimp [V,L]; ring

open Finset in
/-- Beyond the integer roots, each large prime contributes at most two inputs. -/
theorem lowDegree_input_tail (F : IntPoly) (hne : F ≠ 0) (hd : F.natDegree ≤ 2)
    (hs : (rationalPolynomial F).Separable) : InputLogBound F 1 := by
  classical
  obtain ⟨C,hC,hsupp⟩ := polynomialPrimeSupport F hne
  let A := max C 1
  have hA : 1 ≤ A := le_max_right ..
  have hAp : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  refine ⟨2*(Real.log 4+1)*A, by positivity, ?_⟩
  filter_upwards [hsupp,boundedLargePrimeInputs F hs,eventually_gt_atTop (1 : ℝ),
    eventually_ge_atTop B] with X hsupp hnear hX hBX
  obtain ⟨hfinite,hcard⟩ := hnear (A*X)
  have subset : Prod.fst '' divisionPairs F X (aboveScale X) ⊆ Prod.fst ''
      divisionPairs F X (fun p => X < (p : ℝ) ∧ (p : ℝ) ≤ A*X) := by
    rintro _ ⟨⟨m,p⟩,⟨hm,hm',hp,hxp,hdiv⟩,rfl⟩
    have hpre := hsupp (m,p) ⟨hm,hm',hp,trivial,hdiv⟩
    have hdreal : (F.natDegree : ℝ) ≤ 2 := by exact_mod_cast hd
    have hscale : X^((F.natDegree : ℝ)/2) ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX.le (by linarith : (F.natDegree : ℝ)/2 ≤ 1)
    exact ⟨(m,p),⟨hm,hm',hp,⟨hxp,hpre.trans ((mul_le_mul_of_nonneg_left hscale hC.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))⟩,hdiv⟩,rfl⟩
  have hcount : largeSquareInputs F X ≤ 2 * ⌊A*X⌋₊.primeCounting :=
    (Set.ncard_le_ncard subset hfinite).trans (hcard.trans (Nat.mul_le_mul_right _ hd))
  have hAX : X ≤ A*X := le_mul_of_one_le_left (by positivity) hA
  have hlog := Real.log_le_log (by positivity : 0 < X) hAX
  have hpi := hB (A*X) (hBX.trans hAX)
  rw [Real.rpow_one]
  calc
    _ ≤ 2 * (⌊A*X⌋₊.primeCounting : ℝ) := by exact_mod_cast hcount
    _ ≤ 2*((Real.log 4+1)*(A*X)/Real.log (A*X)) := by gcongr
    _ ≤ 2*((Real.log 4+1)*(A*X)/Real.log X) := by
      gcongr
      exact Real.log_pos hX
    _ = _ := by ring

/-- Decreasing the logarithmic exponent preserves an eventual input bound. -/
theorem inputLogBound_mono {F : IntPoly} {k l : ℝ} (hkl : k ≤ l)
    (h : InputLogBound F l) : InputLogBound F k := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with X hX hlog hx
  exact hX.trans (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _) (Real.rpow_le_rpow_of_exponent_le hlog hkl))

/-- Beyond the bad primes the inputs for a coprime product are the union of
the two sets of inputs, even when an input has several prime witnesses. -/
theorem largeSquareInputs_mul_le (G H : IntPoly)
    (hcop : IsCoprime (rationalPolynomial G) (rationalPolynomial H)) :
    ∀ᶠ X : ℝ in atTop, largeSquareInputs (G * H) X ≤ largeSquareInputs G X + largeSquareInputs H X := by
  let g : Fin 2 → IntPoly := ![G,H]
  have pairwise : Pairwise fun i j => IsCoprime (rationalPolynomial (g i)) (rationalPolynomial (g j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hcop | exact hcop.symm
  obtain ⟨M,hM⟩ := eventually_atTop.mp (goodPrime_product g 1 one_ne_zero pairwise)
  filter_upwards [eventually_ge_atTop (M : ℝ)] with X hX
  let inputs := fun F => Prod.fst '' divisionPairs F X (aboveScale X)
  have hsplit : inputs (G*H) = inputs G ∪ inputs H := by
    ext n
    have criterion (p : ℕ) (hp : p.Prime) (hxp : aboveScale X p) :
        (p : ℤ)^2 ∣ (G*H).eval (n : ℤ) ↔ (p : ℤ)^2 ∣ G.eval (n : ℤ) ∨ (p : ℤ)^2 ∣ H.eval (n : ℤ) := by
      have hmp : M ≤ p := by exact_mod_cast hX.trans hxp.le
      simpa [g, Fin.prod_univ_two, Fin.exists_fin_succ] using hM p hmp hp n
    constructor
    · rintro ⟨⟨n,p⟩,⟨hn,h2,hp,hxp,hd⟩,rfl⟩
      rcases (criterion p hp hxp).mp hd with h | h
      · exact Or.inl ⟨(n,p), ⟨hn,h2,hp,hxp,h⟩,rfl⟩
      · exact Or.inr ⟨(n,p), ⟨hn,h2,hp,hxp,h⟩,rfl⟩
    · rintro (⟨⟨n,p⟩,⟨hn,h2,hp,hxp,hd⟩,rfl⟩ | ⟨⟨n,p⟩,⟨hn,h2,hp,hxp,hd⟩,rfl⟩)
      · exact ⟨(n,p), ⟨hn,h2,hp,hxp,(criterion p hp hxp).mpr (Or.inl hd)⟩,rfl⟩
      · exact ⟨(n,p), ⟨hn,h2,hp,hxp,(criterion p hp hxp).mpr (Or.inr hd)⟩,rfl⟩
  change (inputs (G*H)).ncard ≤ (inputs G).ncard + (inputs H).ncard
  rw [hsplit]
  exact Set.ncard_union_le ..

/-- Integer irreducibles of degree zero account for the content.
Positive-degree irreducibles are primitive, so Gauss's lemma applies. -/
theorem inputLogBound_of_factors (F : IntPoly) (hne : F ≠ 0)
    (hs : (rationalPolynomial F).Separable) {k : ℝ} (hk : k ≤ 1)
    (hf : ∀ G : IntPoly, G ∣ F → Irreducible (rationalPolynomial G) → InputLogBound G k) :
    InputLogBound F k := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit u hu =>
    exact inputLogBound_mono hk (lowDegree_input_tail u hne (by simp [natDegree_eq_zero_of_isUnit hu]) hs)
  | mul H G hH hG ih =>
    have hsep : (rationalPolynomial G * rationalPolynomial H).Separable := by
      simpa only [rationalPolynomial, Polynomial.map_mul] using hs
    have hdH : H ∣ G*H := dvd_mul_left ..
    have hdG : G ∣ G*H := dvd_mul_right ..
    have htailH := ih hH (hsep.of_dvd (dvd_mul_left ..)) (fun D hd => hf D (hd.trans hdH))
    have htailG : InputLogBound G k := by
      by_cases h0 : G.natDegree = 0
      · exact inputLogBound_mono hk (lowDegree_input_tail G hG.ne_zero (by omega) (hsep.of_dvd (dvd_mul_right ..)))
      · exact hf G hdG ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hG.isPrimitive h0)).mp hG)
    obtain ⟨A,hA,hGa⟩ := htailG
    obtain ⟨B,hB,hHb⟩ := htailH
    refine ⟨A+B, add_pos hA hB, ?_⟩
    filter_upwards [largeSquareInputs_mul_le G H hsep.isCoprime,hGa,hHb] with X hX hg hh
    calc
      _ ≤ (largeSquareInputs G X : ℝ) + largeSquareInputs H X := by exact_mod_cast hX
      _ ≤ _ := (add_le_add hg hh).trans_eq (by ring)

/-- Apply each degree-specific estimate at the exponent required for the entire
product. Only a cubic factor needs the weaker exponent. -/
theorem factor_degree_input_tail (F : IntPoly) (hne : F ≠ 0)
    (hs : (rationalPolynomial F).Separable) (hd : ∀ d, HasFactorDegree F d → d ≤ 5)
    {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) (hc : HasFactorDegree F 3 → k ≤ 2/3) :
    InputLogBound F k := by
  apply inputLogBound_of_factors F hne hs hk'
  intro G hG hi
  have hdiv := Polynomial.map_dvd (Int.castRingHom ℚ) hG
  have hdeg : (rationalPolynomial G).natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) G
  have hfactor : HasFactorDegree F G.natDegree := ⟨_,hi,hdiv,hdeg⟩
  have hbound := hd _ hfactor
  by_cases hsmall : G.natDegree ≤ 2
  · exact inputLogBound_mono hk' (lowDegree_input_tail G (ne_zero_of_dvd_ne_zero hne hG) hsmall (hs.of_dvd hdiv))
  rcases (by omega : G.natDegree = 3 ∨ G.natDegree = 4 ∨ G.natDegree = 5) with h3 | h4 | h5
  · exact inputLogBound_mono (hc (h3 ▸ hfactor)) (cubic_input_tail G h3 hi)
  · obtain ⟨δ,hδ,C,hC,h⟩ := quartic_input_tail G h4 hi
    exact inputLogBound_of_power G (by linarith : 1-δ < 1) C hC h
  · exact inputLogBound_of_pairTail G (by norm_num : (0.99997:ℝ) < 1) hk
      (quintic_large_prime_tail G ⟨h5,hi⟩).total

/-- Squarefree density for nonzero separable F whose irreducible factors have degree at most five. -/
theorem factor_degree_density (F : IntPoly) (hne : F ≠ 0)
    (hs : (rationalPolynomial F).Separable) (hd : ∀ d, HasFactorDegree F d → d ≤ 5) :
    DensityEstimate F (2/3) ∧ (¬ HasFactorDegree F 3 → DensityEstimate F 1) ∧
    (0 < density F ↔ ¬ fixedPrimeSquare F) := by
  have sieve := smallPrimeSieve F hs
  refine ⟨density_of_sieve_and_input_tail F (by norm_num) (by norm_num) sieve
    (factor_degree_input_tail F hne hs hd (by norm_num) (by norm_num) (fun _ => le_rfl)), ?_,
    localProduct_pos_iff F hs⟩
  intro h3
  exact density_of_sieve_and_input_tail F zero_lt_one le_rfl sieve
    (factor_degree_input_tail F hne hs hd zero_lt_one le_rfl (fun h => (h3 h).elim))

/-- An irreducible factor of multiplicity at least two forces the set of
squarefree inputs to be finite. The primitive integral square descends by
`Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`, the
divisibility form of Gauss's lemma over the integers. -/
theorem repeated_factor_finite (F : IntPoly) (g : Polynomial ℚ) (hi : Irreducible g)
    (hd : g ^ 2 ∣ rationalPolynomial F) : {n : ℤ | Squarefree (F.eval n)}.Finite := by
  let G := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  let P := G.primPart
  obtain ⟨b, hb, hG⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have hbq := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := ℚ) hb
  have hPG : P.map (algebraMap ℤ ℚ) ∣ G.map (algebraMap ℤ ℚ) :=
    Polynomial.map_dvd _ G.primPart_dvd
  change _ ∣ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) g).map _ at hPG
  rw [hG, Algebra.smul_def, Polynomial.algebraMap_apply] at hPG
  have hPg := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hbq)).dvd_mul_left.mp hPG
  have hPF : P * P ∣ F := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (G.isPrimitive_primPart.mul G.isPrimitive_primPart)).mpr
    rw [Polynomial.map_mul]
    exact (mul_dvd_mul hPg hPg).trans (by simpa [sq, rationalPolynomial] using hd)
  have hdeg : P.natDegree ≠ 0 := by
    intro hzero
    have hlow : G.natDegree < g.natDegree := by
      rw [← G.natDegree_primPart, show G.primPart.natDegree = 0 from hzero]
      exact hi.natDegree_pos
    have hz := (IsFractionRing.coeff_integerNormalization_eq_zero_iff (A := ℤ) g g.natDegree).mp
      (coeff_eq_zero_of_natDegree_lt hlow)
    exact hi.ne_zero (leadingCoeff_eq_zero.mp hz)
  let : TendstoCofinite P.eval := P.tendstoCofinite_of_natDegree_ne_zero hdeg
  apply (TendstoCofinite.finite_preimage P.eval (Set.toFinite ({1, -1} : Set ℤ))).subset
  intro n hn
  have hval : P.eval n * P.eval n ∣ F.eval n := by
    simpa using (evalRingHom n).map_dvd hPF
  simpa [Int.isUnit_iff] using (hn (P.eval n) hval)

end
end SquareFreeQuintic
