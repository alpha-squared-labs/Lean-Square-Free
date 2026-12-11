/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricRectangularBezout
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentLocalLengths
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentLocalLengths
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowersAtPrime
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.Tactic

/-! The local losses bound the colength of every ordinary power. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "Point" => Fin 2 → ℂ

set_option maxHeartbeats 1800000 in
/-- With all five length-twelve conic intersections in one split chart,
the cofactor base algebra has colength at most `12 * (s+1).choose 2`.
The pair choice encodes the permitted overlap at the five centres. -/
theorem quadricTangentCofactorColength (N L : A) (a b : Fin 5 → A) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (nn : N≠0) (ln : L≠0) (primitive : IsRelPrime N L)
    (degree : ∀ j, N.degreeOf j≤6 ∧ L.degreeOf j≤6)
    (root : ∀ i, N-C (θ i)*L=(a i)^2*b i)
    (conics : ∀ i, ∃ T : Finset Point, (∀ p∈T, eval p (a i)=0 ∧ eval p L=0) ∧
      12≤∑ p ∈ T, planeAffinePointLength p (a i) L)
    (penalty : Point → ℕ)
    (budget : ∀ T : Finset Point, (∀ p∈T, eval p N=0 ∧ eval p L=0) → ∑ p ∈ T, penalty p≤60)
    (choosePair : ∀ p, eval p N=0 → eval p L=0 → ∃ (i j : Fin 5), i≠j ∧
      planeAffinePointLength p (a i) (a j)≠⊤ ∧
      (∑ k, 2 • planeAffinePointLength p (a k) L)+4 • planeAffinePointLength p (a i) (a j) ≤
        2 • planeAffinePointLength p (a i) L+2 • planeAffinePointLength p (a j) L+(penalty p:ℕ∞))
    (s : ℕ) :
    let I := Ideal.span (Set.range b)
    Module.Finite ℂ (A ⧸ I^s) ∧ finrank ℂ (A ⧸ I^s)≤12*(s+1).choose 2 := by
  classical
  intro I
  let J := Ideal.span ({N,L} : Set A)
  let m := (s+1).choose 2
  have apart (i j : Fin 5) (ne : i≠j) : IsUnit (C (θ i)-C (θ j) : A) := by
    rw [←map_sub]
    exact (IsUnit.mk0 _ (sub_ne_zero.mpr (distinct.ne ne))).map C
  have smaller : J≤I := by
    have eq := rootPencilIdeal N L _ _ _ _ (apart 0 1 (by decide)) (root 0) (root 1)
    change Ideal.span ({(a 0)^2*b 0,(a 1)^2*b 1} : Set A)=J at eq
    rw [←eq]
    exact pairIdealLe (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self 0)))
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self 1)))
  have coversPow : Ideal.span ({N^s,L^s} : Set A)≤I^s := by
    exact pairIdealLe (Ideal.pow_mem_pow (smaller (Ideal.subset_span (by simp))) s)
      (Ideal.pow_mem_pow (smaller (Ideal.subset_span (by simp))) s)
  let _ := (quadricRectangularBezoutBound (pow_ne_zero s nn) (pow_ne_zero s ln)
    (show IsRelPrime (N^s) (L^s) from primitive.pow_left.pow_right)).1
  let _ : Module.Finite ℂ (A ⧸ I^s) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ ℂ coversPow).toLinearMap (Ideal.Quotient.factor_surjective coversPow)
  refine ⟨inferInstance,?_⟩
  obtain ⟨T,support,cap⟩ := quadricRectangularBezoutPoints nn ln primitive
  let len (p : Point) (i : Fin 5) := planeAffinePointLength p (a i) L
  let time (p : Point) := planeAffinePointLength p N L
  let total (p : Point) := ∑ i, 2 • len p i
  have timeBound : (∑ p ∈ T,time p)≤72 := by
    refine cap.trans ?_
    exact_mod_cast (show N.degreeOf 0*L.degreeOf 1+N.degreeOf 1*L.degreeOf 0≤72 from
      add_le_add (Nat.mul_le_mul (degree 0).1 (degree 1).2)
        (Nat.mul_le_mul (degree 1).1 (degree 0).2))
  have onConic (i : Fin 5) : 12≤∑ p ∈ T,len p i := by
    obtain ⟨S,inS,h⟩ := conics i
    refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le))
    intro p hp
    have ⟨zero,den⟩ := inS p hp
    have eq := congrArg (eval p) (root i)
    simp only [map_sub,map_mul,map_pow,den,zero,mul_zero,sub_zero,zero_pow two_ne_zero,zero_mul] at eq
    exact (support p).mpr ⟨eq,den⟩
  have twice : (120:ℕ∞)≤∑ p ∈ T,total p := by
    dsimp only [total]
    rw [sum_comm]
    calc
      _ = ∑ _ : Fin 5, (2:ℕ) • (12:ℕ∞) := by norm_num
      _ ≤ ∑ i, 2 • ∑ p ∈ T,len p i := sum_le_sum (fun i _ => smul_le_smul_of_nonneg_left (onConic i) (Nat.zero_le _))
      _ = _ := sum_congr rfl fun i _ => smul_sum ..
  have boundAt (p : Point) (hp : p∈T) :
      planePointIdealLength p (I^s)+m • total p≤m • (time p+(penalty p:ℕ∞)) := by
    let P : Ideal A := vanishingIdeal ℂ {p}
    let S := Localization.AtPrime P
    let q := algebraMap A S
    let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization P.primeCompl S
    have locRel := planePairRelPrimeAtPrime P nn primitive
    have locRoot (i : Fin 5) : q N-q (C (θ i))*q L=(q (a i))^2*q (b i) := by
      simpa only [map_sub,map_mul,map_pow] using congrArg q (root i)
    obtain ⟨i,j,ne,finite,pick⟩ := choosePair p ((support p).mp hp).1 ((support p).mp hp).2
    let χ := planeAffinePointLength p (a i) (a j)
    let cost := 2 • len p i+2 • len p j
    have loc := quadricTangentLocalBasePowerLoss (q N) (q L) (q ∘ a) (q ∘ b) (fun k => q (C (θ k)))
      locRel locRoot i j (by simpa only [map_sub] using (apart i j ne).map q) s
    have mapBase : (I^s).map q=(Ideal.span (Set.range (q ∘ b)))^s := by
      rw [Ideal.map_pow,show I.map q=Ideal.span (Set.range (q ∘ b)) from
        by rw [show I=Ideal.span (Set.range b) from rfl,Ideal.map_span,Set.range_comp]]
    have lower : planePointIdealLength p (I^s)+m • cost≤m • (time p+4 • χ) := by
      unfold planePointIdealLength
      change Module.length S (S ⧸ (I^s).map q)+m • cost≤_
      rw [mapBase]
      exact loc
    have finite' : m • (4 • χ)≠(⊤:ℕ∞) := by
      rw [←ENat.natCast_toNat (show χ≠⊤ from finite),nsmul_eq_mul,nsmul_eq_mul,←Nat.cast_mul,←Nat.cast_mul]
      exact ENat.natCast_ne_top _
    apply (ENat.add_le_add_iff_right finite').mp
    calc
      _ = planePointIdealLength p (I^s)+m • (total p+4 • χ) := by rw [smul_add,add_assoc]
      _ ≤ planePointIdealLength p (I^s)+m • (cost+(penalty p:ℕ∞)) :=
        add_le_add le_rfl (smul_le_smul_of_nonneg_left pick (Nat.zero_le _))
      _ = (planePointIdealLength p (I^s)+m • cost)+m • (penalty p:ℕ∞) := by rw [smul_add,add_assoc]
      _ ≤ m • (time p+4 • χ)+m • (penalty p:ℕ∞) := add_le_add lower le_rfl
      _ = _ := by simp only [smul_add]; exact add_right_comm _ _ _
  have summed := sum_le_sum (fun p hp => boundAt p hp)
  simp only [sum_add_distrib,←smul_sum] at summed
  have budget' : (∑ p ∈ T, (penalty p:ℕ∞))≤60 := by
    rw [←Nat.cast_sum]
    exact_mod_cast budget T (fun p hp => (support p).mp hp)
  have supportI (p : Point) (h : I^s≤vanishingIdeal ℂ {p}) : p∈T := by
    apply (support p).mpr
    have prime : (vanishingIdeal ℂ {p} : Ideal A).IsPrime := inferInstance
    have vanish (P : A) (hp : P∈J) : eval p P=0 :=
      (mem_vanishingIdeal_singleton_iff p P).mp (prime.mem_of_pow_mem s (h (Ideal.pow_mem_pow (smaller hp) s)))
    exact ⟨vanish N (Ideal.subset_span (by simp)),vanish L (Ideal.subset_span (by simp))⟩
  rw [←planeAffineIdealLengthOn (I^s) T supportI] at summed
  have overall : (finrank ℂ (A ⧸ I^s) : ℕ∞)+m • (120:ℕ∞)≤m • (132:ℕ∞) :=
    (add_le_add le_rfl (smul_le_smul_of_nonneg_left twice (Nat.zero_le _))).trans
      (summed.trans (smul_le_smul_of_nonneg_left (add_le_add timeBound budget') (Nat.zero_le _)))
  have bound : finrank ℂ (A ⧸ I^s)+m*120≤m*132 := by
    rw [nsmul_eq_mul,nsmul_eq_mul] at overall
    change (finrank ℂ (A ⧸ I^s) : ℕ∞)+(m:ℕ∞)*((120:ℕ):ℕ∞)≤(m:ℕ∞)*((132:ℕ):ℕ∞) at overall
    rw [←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add] at overall
    exact_mod_cast overall
  change finrank ℂ (A ⧸ I^s)≤12*m
  omega

end
end SquareFreeQuintic
