/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-! A local extension step for rational restrictions along a smooth line. -/

@[expose] public section
namespace SquareFreeQuintic

open IsLocalRing
open MvPolynomial
open scoped Polynomial

/-- At a height-one prime of an affine hypersurface, a nonvanishing
partial derivative gives a DVR in the hypersurface's own function field. -/
theorem hypersurfaceHeightOneDvr {k σ : Type*} [Field k] [Finite σ]
    (F : MvPolynomial σ k) [(Ideal.span {F}).IsPrime]
    (P : Ideal (MvPolynomial σ k ⧸ Ideal.span {F})) [P.IsPrime]
    (height : P.height = 1) (j : σ)
    (derivative : pderiv j F ∉ P.comap (Ideal.Quotient.mk (Ideal.span {F}))) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  have := Ideal.isRegularLocalRing_localization_of_derivation_notMem P (D := pderiv j) derivative
  rw [TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one,
    IsLocalization.AtPrime.ringKrullDim_eq_height P, height]
  rfl

/-- In a local domain with a prime parameter and a second parameter
nonzero modulo the first, a fraction regular at every smaller prime
extends across the closed point. The condition at the smaller prime
is expressed by a denominator outside that prime. -/
theorem fractionRegularAtLinePoint {R K : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (u v : R) (prime : Prime u) (apart : ¬u ∣ v)
    (hu : u ∈ maximalIdeal R) (hv : v ∈ maximalIdeal R) (x : K)
    (regular : ∀ P : Ideal R, P.IsPrime → P < maximalIdeal R →
      ∃ s : R, s ∉ P ∧ algebraMap R K s*x ∈ (algebraMap R K).range) :
    x ∈ (algebraMap R K).range := by
  let a := algebraMap R K
  let I : Ideal R := (Algebra.linearMap R K).range.comap (LinearMap.toSpanSingleton R K x)
  have mem (s : R) : s ∈ I ↔ a s*x ∈ a.range := by
    change s • x ∈ (Algebra.linearMap R K).range ↔ _
    rw [Algebra.smul_def]
    rfl
  have inside (P : Ideal R) (hp : P.IsPrime) (inc : I ≤ P) : P = maximalIdeal R := by
    apply (le_maximalIdeal hp.ne_top).antisymm
    by_contra h
    obtain ⟨s,hs,eq⟩ := regular P hp (lt_of_le_not_ge (le_maximalIdeal hp.ne_top) h)
    exact hs (inc ((mem s).mpr eq))
  have radical : maximalIdeal R ≤ I.radical := by
    rw [Ideal.radical_eq_sInf,le_sInf_iff]
    rintro P ⟨inc,hp⟩
    exact (inside P hp inc).ge
  obtain ⟨m,hm⟩ := Ideal.mem_radical_iff.mp (radical hu)
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (radical hv)
  obtain ⟨g,hg⟩ := (mem _).mp hm
  obtain ⟨h,hh⟩ := (mem _).mp hn
  have eq : v^n*g = u^m*h := by
    apply IsFractionRing.injective R K
    change a (v^n*g) = a (u^m*h)
    rw [map_mul,map_mul,hg,hh,←mul_assoc,←mul_assoc,mul_comm (a (v^n)) (a (u^m))]
  obtain ⟨q,hq⟩ := prime.pow_dvd_of_dvd_mul_left m
    (fun d => apart (prime.dvd_of_dvd_pow d)) ⟨h,eq⟩
  have nu : a (u^m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero _ prime.ne_zero)
  refine ⟨q,mul_left_cancel₀ nu ?_⟩
  change a (u^m)*a q = a (u^m)*x
  rw [←map_mul,←hq,hg]

/-- A rational function on a projective line which is regular in every
finite chart and has nonpositive degree at infinity is constant. -/
theorem ratFuncConstantOfRegularLine {k : Type*} [Field k] [IsAlgClosed k]
    (x : RatFunc k)
    (finiteChart : ∀ a : k, ∃ g h : k[X], h.eval a ≠ 0 ∧
      x = algebraMap k[X] (RatFunc k) g / algebraMap k[X] (RatFunc k) h)
    (infinity : x.intDegree ≤ 0) : ∃ c : k, x = RatFunc.C c := by
  have denDegree : x.denom.natDegree = 0 := by
    by_contra hn
    have degree : x.denom.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree x.denom_ne_zero]
      exact_mod_cast hn
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root x.denom degree
    change x.denom.eval a = 0 at ha
    obtain ⟨g,h,live,rep⟩ := finiteChart a
    have hnz : h ≠ 0 := fun he => live (he ▸ Polynomial.eval_zero)
    have cross := (div_eq_div_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hnz)).mp (x.num_div_denom.trans rep)
    have eqn : x.num*h = g*x.denom := RatFunc.algebraMap_injective k (by
      simpa only [map_mul] using cross)
    have v := congrArg (Polynomial.eval a) eqn
    rw [Polynomial.eval_mul,Polynomial.eval_mul,ha,mul_zero] at v
    have numZero := (mul_eq_zero.mp v).resolve_right live
    obtain ⟨s,t,bezout⟩ := x.isCoprime_num_denom
    have one := congrArg (Polynomial.eval a) bezout
    simp [numZero,ha] at one
  have one : x.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero x.monic_denom denDegree
  have numerator : x.num.natDegree = 0 := by
    rw [RatFunc.intDegree,denDegree,Nat.cast_zero,sub_zero] at infinity
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast infinity)
  refine ⟨x.num.coeff 0,?_⟩
  have equal := x.num_div_denom
  rw [one,map_one,div_one,Polynomial.eq_C_of_natDegree_eq_zero numerator] at equal
  exact equal.symm

end SquareFreeQuintic
