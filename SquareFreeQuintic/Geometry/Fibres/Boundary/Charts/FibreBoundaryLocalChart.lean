/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeField
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Localizing a base surface chart at a contained coordinate vertex or line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

private noncomputable def coordinateQuotient {k σ : Type} [Field k] (s : Set σ) :
    (MvPolynomial σ k ⧸ Ideal.span ((X : σ → MvPolynomial σ k) '' s)) ≃ₐ[k] MvPolynomial {i : σ // i∉s} k := by
  classical
  let π := aeval (R := k) (fun i : σ => if hi : i∈s then 0 else X (R := k) (⟨i,hi⟩ : {i // i∉s}))
  let ι := rename (R := k) (Subtype.val : {i : σ // i∉s} → σ)
  have split : π.comp ι=AlgHom.id k _ := by
    apply algHom_ext; intro i; simp [π,ι,i.property]
  have retract : ι.comp π=aeval (R := k) (fun i : σ => if i∈sᶜ then X (R := k) i else 0) := by
    apply algHom_ext; intro i
    by_cases hi : i∈s <;> simp [π,ι,hi]
  have ker : Ideal.span (X '' s)=RingHom.ker π.toRingHom := by
    rw [span_X_image_eq_ker_aeval_ite_mem,←retract]
    ext f
    change ι (π f)=0 ↔ π f=0
    exact (rename_injective _ Subtype.val_injective).eq_iff' (map_zero ι)
  exact (Ideal.quotientEquivAlgOfEq k ker).trans (Ideal.quotientKerAlgEquivOfRightInverse
    (f := π) (g := ι) fun f => DFunLike.congr_fun split f)

/-- On an affine chart of the base, setting the complementary coordinates
to zero cuts out precisely the coordinate stratum, also after passing to
the coordinate ring of any surface containing it. -/
theorem fibreBoundaryChartStratum {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k)) (s : Set σ)
    (contains : I≤Ideal.span ((X : σ → MvPolynomial σ k) '' s)) :
    let J := Ideal.span ((X : σ → MvPolynomial σ k) '' s)
    let A := MvPolynomial σ k ⧸ I
    let P := J.map (Ideal.Quotient.mk I)
    P.IsPrime ∧ Nonempty ((A ⧸ P) ≃ₐ[k] MvPolynomial {i : σ // i∉s} k) := by
  classical
  intro J A P
  have : J.IsPrime := span_X_image_isPrime s
  refine ⟨Ideal.isPrime_map_quotientMk_of_isPrime contains,?_⟩
  exact ⟨(DoubleQuot.quotQuotEquivQuotOfLEₐ k contains).trans (coordinateQuotient (k := k) s)⟩

/-- The base residue field at the generic point is the rational function
field in the surviving affine coordinates. This gives k at a vertex and
one transcendental coordinate at the generic point of a line. -/
theorem fibreBoundaryChartResidueField {k σ : Type} [Field k] (I : Ideal (MvPolynomial σ k)) (s : Set σ)
    (contains : I≤Ideal.span ((X : σ → MvPolynomial σ k) '' s)) :
    let P := (Ideal.span ((X : σ → MvPolynomial σ k) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    Nonempty (P.ResidueField ≃ₐ[k] FractionRing (MvPolynomial {i : σ // i∉s} k)) := by
  intro P
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  obtain ⟨_,⟨e⟩⟩ := fibreBoundaryChartStratum I s contains
  exact ⟨IsFractionRing.algEquivOfAlgEquiv (A := (MvPolynomial σ k ⧸ I) ⧸ P) e⟩

/-- At the generic point of a contained coordinate stratum the omitted
coordinates generate the maximal ideal. Its local dimension plus the number
of remaining affine coordinates is at most the dimension of the surface chart. -/
theorem fibreBoundaryChartLocalDimension {k σ : Type} [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    (s : Set σ) (contains : I≤Ideal.span ((X : σ → MvPolynomial σ k) '' s)) :
    let J := Ideal.span ((X : σ → MvPolynomial σ k) '' s)
    let A := MvPolynomial σ k ⧸ I
    let P := J.map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let R := Localization.AtPrime P
    let u (i : s) := algebraMap A R (Ideal.Quotient.mk I (X i.val))
    maximalIdeal R=Ideal.span (Set.range u) ∧
      ringKrullDim R+(Nat.card {i : σ // i∉s}:WithBot ℕ∞)≤ringKrullDim A := by
  classical
  intro J A P R u
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  obtain ⟨_,⟨e⟩⟩ := fibreBoundaryChartStratum I s contains
  constructor
  · rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P]
    change (Ideal.map (algebraMap A R) (Ideal.map (Ideal.Quotient.mk I) (Ideal.span _)))=_
    refine ((congrArg (Ideal.map (algebraMap A R)) (Ideal.map_span (Ideal.Quotient.mk I) _)).trans
      (Ideal.map_span (algebraMap A R) _)).trans ?_
    rw [Set.image_image,Set.image_image]
    congr 1
    ext a
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.property,h⟩⟩
  · have dim : ringKrullDim (A ⧸ P)=(Nat.card {i : σ // i∉s}:WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field,zero_add]
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P R,←dim]
    let z : PrimeSpectrum A := ⟨P,inst⟩
    have e' : PrimeSpectrum (A ⧸ P) ≃o Set.Ici z := Ideal.primeSpectrumQuotientOrderIsoZeroLocus P
    have coht : ringKrullDim (A ⧸ P)=(Order.coheight z:WithBot ℕ∞) :=
      (Order.krullDim_eq_of_orderIso e').trans (Order.coheight_eq_krullDim_Ici z).symm
    rw [coht,←WithBot.coe_add,show P.height=Order.height z from PrimeSpectrum.height_eq_orderHeight z]
    rw [ringKrullDim,Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact_mod_cast le_iSup (fun t : PrimeSpectrum A => Order.height t+Order.coheight t) z

end
end SquareFreeQuintic
