/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineLocal
public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairParameterPowers
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineLocal
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineChart
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic

/-! Length comparison for ideals and ideal subquotients on the double affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open IsLocalRing MvPolynomial
open scoped TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
local notation "A₈" => MvPolynomial (Fin 8) ℂ
local notation "S₂" => MvPolynomial Bool A₈

private def imageLength {R : Type*} [CommRing R] (I J : Ideal R) : ℕ∞ :=
  Module.length R (Submodule.map I.mkQ J)

private theorem flatImageLength {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) (flat : f.Flat) (closed : (maximalIdeal R).map f=maximalIdeal S) (I J : Ideal R) :
    Module.length S (Submodule.map (I.map f).mkQ (J.map f))=Module.length R (Submodule.map I.mkQ J) := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Module.Flat R S := flat
  let _ : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr closed.le
  let V := Submodule.map I.mkQ J
  let W := Submodule.map (I.map f).mkQ (J.map f)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm.toLinearEquiv
  have one : Module.length S (S ⧸ maximalIdeal S)=1 :=
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal S).out)
  have elem (a : R) : e (1 ⊗ₜ[R] I.mkQ a)=(I.map f).mkQ (f a) := by
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm (1 ⊗ₜ[R] (Ideal.Quotient.mk I a))=_
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,Algebra.smul_def,mul_one]; rfl
  have image : (V.baseChange S).map e.toLinearMap=W := by
    rw [Submodule.baseChange_eq_span,Submodule.map_span]
    change _ = Submodule.map (I.map f).mkQ (Submodule.span S (f '' (J : Set R)))
    rw [Submodule.map_span]
    apply congrArg (Submodule.span S)
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,rfl⟩
      exact ⟨f a,⟨a,ha,rfl⟩,(elem a).symm⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,elem a⟩
  have lens : Module.length S (V.baseChange S)=Module.length S ((V.baseChange S).map e.toLinearMap) :=
    LinearEquiv.length_eq (Submodule.equivMapOfInjective e.toLinearMap e.injective (V.baseChange S))
  rw [image] at lens
  change Module.length S W=Module.length R V
  calc
    _ = Module.length S (V.baseChange S) := lens.symm
    _ = Module.length S (S ⊗[R] V) := (Submodule.toBaseChange.toLinearEquiv S V).length_eq.symm
    _ = _ := by rw [IsLocalRing.length_baseChange,show (maximalIdeal R).map (algebraMap R S)=_ from closed,one,mul_one]

private theorem localImages {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : Ideal R) [P.IsPrime] (Q : Ideal S) [Q.IsPrime] (contracts : P=Q.comap f) (I : Ideal R) :
    ((I.map (algebraMap _ (Localization.AtPrime P))).map (Localization.localRingHom P Q f contracts))=
      (I.map f).map (algebraMap _ (Localization.AtPrime Q)) := by
  rw [Ideal.map_map,Ideal.map_map]
  congr 1
  exact RingHom.ext (Localization.localRingHom_to_map P Q f contracts)

private theorem scaleImages (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : Ideal A₈) [Q.IsPrime]
    (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) :
    let T := Q.map (C : A₈ →+* S₂)
    letI : T.IsPrime := coneAffineScalePrime Q
    let k := algebraMap S₂ (Localization.AtPrime T)
    (I.map (coneAffineScale p q idx)).map k = ((I.map (coneAffineDehom p q idx).toRingHom).map C).map k := by
  intro T k
  let _ : T.IsPrime := coneAffineScalePrime Q
  let δ := coneAffineDehom p q idx
  let φ := coneAffineScale p q idx
  have live (b : Bool) : X b∉T := by
    change X b ∉ Q.map C
    rw [←Ideal.mk_ker (I := Q),←MvPolynomial.ker_map]
    change MvPolynomial.map (Ideal.Quotient.mk Q) (X b)≠0
    simp
  have unit (b : Bool) : IsUnit (k (X b)) := IsLocalization.map_units (Localization.AtPrime T) (⟨_,live b⟩ : T.primeCompl)
  have test (K : Ideal (Localization.AtPrime T)) {F : BiPoly 5} {a b : ℕ} (deg : bidegree F a b) :
      k (φ F)∈K ↔ k (C (δ F))∈K := by
    rw [show φ F=_ from chartMonomial p q idx deg,map_mul,map_mul,map_pow,map_pow]
    rw [K.mul_unit_mem_iff_mem ((unit true).pow b),K.mul_unit_mem_iff_mem ((unit false).pow a)]
  simp only [Ideal.map_map]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply homogeneousLe hi
    intro F a b deg hF
    exact (test _ deg).mpr (Ideal.mem_map_of_mem (k.comp (C.comp δ.toRingHom)) hF)
  · apply Ideal.map_le_iff_le_comap.mpr
    apply homogeneousLe hi
    intro F a b deg hF
    exact (test _ deg).mp (Ideal.mem_map_of_mem (k.comp φ) hF)

private theorem localMappedLength {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : PrimeSpectrum R) (Q : PrimeSpectrum S) (h : P.asIdeal=Q.asIdeal.comap f)
    (flat : (Localization.localRingHom P.asIdeal Q.asIdeal f h).Flat)
    (closed : (maximalIdeal (Localization.AtPrime P.asIdeal)).map (Localization.localRingHom P.asIdeal Q.asIdeal f h)=
      maximalIdeal (Localization.AtPrime Q.asIdeal)) (I J : Ideal R) :
    coneLocalSubquotientLength I J P=coneLocalSubquotientLength (I.map f) (J.map f) Q := by
  have len := flatImageLength (Localization.localRingHom P.asIdeal Q.asIdeal f h) flat closed
    (I.map (algebraMap _ (Localization.AtPrime P.asIdeal))) (J.map (algebraMap _ (Localization.AtPrime P.asIdeal)))
  rw [localImages f P.asIdeal Q.asIdeal h I,localImages f P.asIdeal Q.asIdeal h J] at len
  exact len.symm

private theorem localBijectiveLength {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : PrimeSpectrum R) (Q : PrimeSpectrum S) (h : P.asIdeal=Q.asIdeal.comap f)
    (bij : Function.Bijective (Localization.localRingHom P.asIdeal Q.asIdeal f h)) (I J : Ideal R) :
    coneLocalSubquotientLength I J P=coneLocalSubquotientLength (I.map f) (J.map f) Q :=
  localMappedLength f P Q h (RingHom.Flat.of_bijective bij)
    (IsLocalRing.map_maximalIdeal_of_surjective _ bij.surjective) I J

private theorem polynomialLocalLength {R : Type*} [CommRing R] (Q : PrimeSpectrum R) (I J : Ideal R)
    (U : PrimeSpectrum (MvPolynomial Bool R)) (eqn : U.asIdeal=Q.asIdeal.map C) :
    coneLocalSubquotientLength I J Q=coneLocalSubquotientLength (I.map C) (J.map C) U := by
  let c := (C : R →+* MvPolynomial Bool R)
  have base : Q.asIdeal=U.asIdeal.comap c := by
    ext z
    change z∈Q.asIdeal ↔ c z∈U.asIdeal
    rw [eqn]
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hz; simpa [c] using (MvPolynomial.mem_map_C_iff.mp hz) 0
  have flat : c.Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R (MvPolynomial Bool R))
  apply localMappedLength c Q U base (flat.localRingHom U.asIdeal Q.asIdeal base)
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal Q.asIdeal (Localization.AtPrime Q.asIdeal),
    localImages c Q.asIdeal U.asIdeal base,←eqn,IsLocalization.AtPrime.map_eq_maximalIdeal]

/-- At the closure of any chart prime, localization preserves the length
of every homogeneous ideal subquotient, including infinite lengths. -/
theorem coneAffineSubquotientLength (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : PrimeSpectrum A₈)
    (I J : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) (hj : J.IsHomogeneous (coneDegreeSpace 5)) :
    let P := coneAffineClosure p q idx Q.asIdeal
    let δ := (coneAffineDehom p q idx).toRingHom
    coneLocalSubquotientLength I J ⟨P,coneAffineClosurePrime p q idx Q.asIdeal⟩=coneLocalSubquotientLength (I.map δ) (J.map δ) Q := by
  intro P δ
  let f := coneAffineScale p q idx
  let c := (C : A₈ →+* S₂)
  let T := Q.asIdeal.map c
  let _ : T.IsPrime := coneAffineScalePrime Q.asIdeal
  let _ : P.IsPrime := coneAffineClosurePrime p q idx Q.asIdeal
  have contracts : P=T.comap f := (coneAffineScaleComap p q idx Q.asIdeal).symm
  have aux (P' : Ideal (BiPoly 5)) [P'.IsPrime] (h : P'=T.comap f) : Function.Bijective (Localization.localRingHom P' T f h) := by
    subst P'
    exact coneAffineLocalBijective p q idx Q.asIdeal
  have bij := aux P contracts
  let U : PrimeSpectrum S₂ := ⟨T,coneAffineScalePrime Q.asIdeal⟩
  let P' : PrimeSpectrum (BiPoly 5) := ⟨P,coneAffineClosurePrime p q idx Q.asIdeal⟩
  have left := localBijectiveLength f P' U contracts bij I J
  have right := polynomialLocalLength Q (I.map δ) (J.map δ) U rfl
  have aligned := congrArg₂ (imageLength (R := Localization.AtPrime T)) (scaleImages p q idx Q.asIdeal I hi) (scaleImages p q idx Q.asIdeal J hj)
  exact left.trans (aligned.trans right.symm)

private theorem fullLength {R : Type*} [CommRing R] (K : Ideal R) (s : PrimeSpectrum R) :
      coneLocalSubquotientLength K ⊤ s=coneLocalQuotientLength K s := by
    dsimp only [coneLocalSubquotientLength,coneLocalQuotientLength]
    rw [Ideal.map_top,(Submodule.map_mkQ_eq_top _ _).mpr (sup_top_eq _),Module.length_top]

/-- The same comparison for the localized quotient ring itself. -/
theorem coneAffineQuotientLength (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8) (Q : PrimeSpectrum A₈)
    (I : Ideal (BiPoly 5)) (hi : I.IsHomogeneous (coneDegreeSpace 5)) :
    coneLocalQuotientLength I ⟨coneAffineClosure p q idx Q.asIdeal,coneAffineClosurePrime p q idx Q.asIdeal⟩=
      coneLocalQuotientLength (I.map (coneAffineDehom p q idx).toRingHom) Q := by
  have both := coneAffineSubquotientLength p q idx Q I ⊤ hi (Ideal.IsHomogeneous.top _)
  dsimp only at both
  rwa [Ideal.map_top,fullLength,fullLength] at both

end
end SquareFreeQuintic
