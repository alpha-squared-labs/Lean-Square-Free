/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticRigidity
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Adjoin.Field

/-! The finite set of centered monic degree-six polynomials with the five
marked critical values, independently of the moving parameter line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- The monic centered sextics with five distinct prescribed labeled critical
values form a finite set. On each irreducible component of the coefficient
equations the Vandermonde equations force every complex derivation to
annihilate the five coefficients, so they lie in the constant field. -/
theorem sexticCriticalCatalog (θ : Fin 5 → ℂ) (distinct : Function.Injective θ) :
    {c : Fin 5 → ℂ | ∃ z : Fin 5 → ℂ, (∀ i,sexticValue c (z i)=θ i) ∧ (∀ i,sexticSlope c (z i)=0)}.Finite := by
  classical
  let R := MvPolynomial (Fin 5 ⊕ Fin 5) ℂ
  let c (j : Fin 5) : R := X (.inl j)
  let z (j : Fin 5) : R := X (.inr j)
  let V (i) := sexticValue c (z i)-C (θ i)
  let S (i) := sexticSlope c (z i)
  let I : Ideal R := Ideal.span (Set.range V ∪ Set.range S)
  have vc (i) : V i∈I := Ideal.subset_span (Or.inl ⟨i,rfl⟩)
  have sc (i) : S i∈I := Ideal.subset_span (Or.inr ⟨i,rfl⟩)
  have component (J : Ideal R) (minimal : J∈I.minimalPrimes) :
      ∃ v : Fin 5 → ℂ, ∀ j,c j-C (v j)∈J := by
    let : J.IsPrime := minimal.1.1
    let F := FractionRing (R ⧸ J)
    let ι := algebraMap (R ⧸ J) F
    let φ := ι.comp (Ideal.Quotient.mk J)
    have const (x : ℂ) : φ (C x)=algebraMap ℂ F x := by
      change algebraMap (R ⧸ J) F (algebraMap ℂ (R ⧸ J) x)=_
      exact (IsScalarTower.algebraMap_apply ..).symm
    have kills {v : R} (h : v∈I) : φ v=0 := by
      change ι (Ideal.Quotient.mk J v)=0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (minimal.1.2 h),map_zero]
    have eqn (i) : sexticValue (φ ∘ c) (φ (z i))=algebraMap ℂ F (θ i) := by
      have h := kills (vc i)
      simpa only [V,sexticValue,map_sub,map_add,map_mul,map_pow,const,sub_eq_zero,Function.comp_apply] using h
    have crit (i) : sexticSlope (φ ∘ c) (φ (z i))=0 := by
      have h := kills (sc i)
      norm_num [S,sexticSlope,Function.comp_apply] at h ⊢
      simpa only [show φ (6:R)=(6:F) from map_natCast φ 6,show φ (4:R)=(4:F) from map_natCast φ 4,show φ (3:R)=(3:F) from map_natCast φ 3,show φ (2:R)=(2:F) from map_natCast φ 2] using h
    have alg := sexticCriticalCoefficientsAlgebraic θ distinct (φ ∘ c) (φ ∘ z) eqn crit
    have existsConst (j) : ∃ u : ℂ,algebraMap ℂ F u=φ (c j) :=
      (alg j).isIntegral.mem_range_algebraMap_of_minpoly_splits (K := ℂ) (IsAlgClosed.splits _)
    choose v hv using existsConst
    refine ⟨v,fun j => Ideal.Quotient.eq_zero_iff_mem.mp ((IsFractionRing.injective (R ⧸ J) F) ?_)⟩
    change φ (c j-C (v j))=ι 0
    rw [map_sub,const,hv,sub_self,map_zero]
  choose v hv using fun J : I.minimalPrimes => component J.val J.property
  have finite := I.finite_minimalPrimes_of_isNoetherianRing
  let := finite.fintype
  apply (Set.finite_range v).subset
  rintro w ⟨s,values,critical⟩
  let φ := eval (Sum.elim w s)
  have contains : I≤RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · change φ (V i)=0
      simpa [φ,V,c,z,sexticValue] using sub_eq_zero.mpr (values i)
    · change φ (S i)=0
      simpa [φ,S,c,z,sexticSlope] using critical i
  let : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨J,mem,le⟩ := Ideal.exists_minimalPrimes_le contains
  refine ⟨⟨J,mem⟩,funext fun j => ?_⟩
  have kill : φ (c j-C (v ⟨J,mem⟩ j))=0 := le (hv ⟨J,mem⟩ j)
  simpa [φ,c] using (sub_eq_zero.mp (show w j-v ⟨J,mem⟩ j=0 by simpa [φ,c] using kill)).symm

end
end SquareFreeQuintic
