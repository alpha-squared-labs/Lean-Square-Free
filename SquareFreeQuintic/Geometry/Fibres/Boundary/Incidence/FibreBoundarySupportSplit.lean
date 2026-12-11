/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportPolynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

/-! Splitting a labelled supported variable while retaining the entire localized incidence ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- A chart homomorphism presents the target as the stalk at the indicated
prime. The algebra structure in the localization statement is fixed by the map. -/
def fibreBoundaryPresentsStalk {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) (P : PrimeSpectrum A) : Prop :=
  P.asIdeal.primeCompl.IsLocalizationMap f

/-- Every ideal retains its local colength in a stalk presentation. -/
theorem fibreBoundaryPresentedLength {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) (P : PrimeSpectrum A) (h : fibreBoundaryPresentsStalk f P) (J : Ideal A) :
    coneLocalQuotientLength J P=Module.length T (T ⧸ J.map f) := by
  let _ := f.toAlgebra
  let _ : IsLocalization.AtPrime T P.asIdeal := ⟨h⟩
  let S := Localization.AtPrime P.asIdeal
  let E := IsLocalization.algEquiv P.asIdeal.primeCompl S T
  have square : E.toRingHom.comp (algebraMap A S)=f := RingHom.ext E.commutes
  have image : (J.map (algebraMap A S)).map E.toRingHom=J.map f := by rw [Ideal.map_map,square]
  change Module.length S (S ⧸ J.map (algebraMap A S))=_
  rw [Module.length_quotient,Module.length_quotient,←image,←Ideal.coheight_comap_of_surjective E.toRingHom E.surjective,
    Ideal.comap_map_of_bijective E.toRingHom E.bijective]

private theorem equivStalk {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
    (e : B ≃+* A) (f : A →+* T) (P : PrimeSpectrum A) (h : fibreBoundaryPresentsStalk f P) :
    fibreBoundaryPresentsStalk (f.comp e.toRingHom) (PrimeSpectrum.comap e.toRingHom P) := by
  let _ := f.toAlgebra
  let _ : IsLocalization.AtPrime T P.asIdeal := ⟨h⟩
  have H := IsLocalization.isLocalization_of_base_ringEquiv P.asIdeal.primeCompl T e.symm
  have eqn : P.asIdeal.primeCompl.map e.symm=(P.asIdeal.comap e.toRingHom).primeCompl := by
    ext b
    change (∃ a, a∉P.asIdeal ∧ e.symm a=b) ↔ e b∉P.asIdeal
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · exact fun hb => ⟨e b,hb,e.symm_apply_apply _⟩
  rw [eqn] at H
  let _ := (f.comp e.toRingHom).toAlgebra
  exact H.toIsLocalizationMap

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem polynomialStalk {A T : Type} [CommRing A] [CommRing T] [IsLocalRing T]
    (f : A →+* T) (P : PrimeSpectrum A) (h : fibreBoundaryPresentsStalk f P) :
    let g := (algebraMap (Polynomial T) (fibreBoundarySupportLocalRing T)).comp (Polynomial.mapRingHom f)
    ∃ Q : PrimeSpectrum (Polynomial A), Q.asIdeal=P.asIdeal.map Polynomial.C ⊔ Ideal.span {Polynomial.X} ∧
      fibreBoundaryPresentsStalk g Q := by
  intro g
  let _ := f.toAlgebra
  let _ : IsLocalization.AtPrime T P.asIdeal := ⟨h⟩
  let V := Polynomial A
  let W := Polynomial T
  let U := fibreBoundarySupportLocalRing T
  let M := P.asIdeal.primeCompl.map (Polynomial.C : A →+* V)
  let z : PrimeSpectrum W := ⟨fibreBoundarySupportCentre T,inferInstance⟩
  let Q := PrimeSpectrum.comap (algebraMap V W) z
  have loc : IsLocalization.AtPrime U Q.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M U z.asIdeal
  let c := (Polynomial.constantCoeff : V →+* A)
  have contracted : Q.asIdeal=P.asIdeal.comap c := by
    ext a
    change residue T (Polynomial.constantCoeff (Polynomial.map f a))=0 ↔ c a∈P.asIdeal
    rw [Polynomial.constantCoeff_apply,Polynomial.coeff_map]
    exact (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff T P.asIdeal (a.coeff 0))
  have onto : Function.Surjective c := fun a => ⟨Polynomial.C a,by simp [c]⟩
  have retract : c.comp Polynomial.C=RingHom.id A := RingHom.ext fun a => by simp [c]
  have base : (P.asIdeal.map Polynomial.C).map c=P.asIdeal := by rw [Ideal.map_map,retract,Ideal.map_id]
  have maps : algebraMap V U=g := IsScalarTower.algebraMap_eq V W U
  have presented : fibreBoundaryPresentsStalk g Q := by
    have H := loc.toIsLocalizationMap
    rw [maps] at H
    exact H
  refine ⟨Q,?_,presented⟩
  calc
    Q.asIdeal = ((P.asIdeal.map Polynomial.C).map c).comap c := by rw [base,contracted]
    _ = _ := by rw [Ideal.comap_map_of_surjective c onto,←RingHom.ker_eq_comap_bot,
      show RingHom.ker c=_ from Polynomial.ker_constantCoeff]

/-- Separate the variable labelled by `none` and send the other labels into
the coefficient stalk. The new variable is the monic support variable. -/
def fibreBoundarySplitMap {A T : Type} [CommRing A] [Algebra ℂ A] [CommRing T] [IsLocalRing T] [Algebra ℂ T]
    {n : ℕ} (e : Fin (n+1) ≃ Option (Fin n)) (f : MvPolynomial (Fin n) A →ₐ[ℂ] T) :
    MvPolynomial (Fin (n+1)) A →ₐ[ℂ] fibreBoundarySupportLocalRing T :=
  let E := ((renameEquiv A e).trans (optionEquivLeft A (Fin n))).restrictScalars ℂ
  (IsScalarTower.toAlgHom ℂ (Polynomial T) _).comp ((Polynomial.mapAlgHom f).comp E.toAlgHom)

/-- The base coefficients and all originally labelled coordinates under one split. -/
theorem fibreBoundarySplitCoordinates {A T : Type} [CommRing A] [Algebra ℂ A]
    [CommRing T] [IsLocalRing T] [Algebra ℂ T] {n : ℕ} (e : Fin (n+1) ≃ Option (Fin n))
    (f : MvPolynomial (Fin n) A →ₐ[ℂ] T) :
    let F := fibreBoundarySplitMap e f
    let k := Algebra.algHom ℂ T (fibreBoundarySupportLocalRing T)
    (∀ a : A,F (C a)=k (f (C a))) ∧
      ∀ i : Fin (n+1), F (X i)=(e i).elim (fibreBoundarySupportVariable T) (fun j => k (f (X j))) := by
  intro F k
  let E := (renameEquiv A e).trans (optionEquivLeft A (Fin n))
  let U := fibreBoundarySupportLocalRing T
  constructor
  · intro a
    change algebraMap (Polynomial T) U (Polynomial.map f.toRingHom (E (C a)))=_
    rw [show E (C a)=Polynomial.C (C a) by simp [E,renameEquiv_apply,optionEquivLeft_C],Polynomial.map_C]
    rfl
  · intro i
    change algebraMap (Polynomial T) U (Polynomial.map f.toRingHom (E (X i)))=_
    cases he : e i with
    | none =>
      rw [show E (X i)=Polynomial.X by simp [E,renameEquiv_apply,he,optionEquivLeft_X_none],Polynomial.map_X]
      rfl
    | some j =>
      rw [show E (X i)=Polynomial.C (X j) by simp [E,renameEquiv_apply,he,optionEquivLeft_X_some],Polynomial.map_C]
      rfl

/-- Extend a stalk presentation by one labelled support coordinate. Its prime
is generated by the old base centre and precisely the indicated coordinates. -/
theorem fibreBoundarySplitStalk {A T : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    [CommRing T] [IsLocalRing T] [Algebra ℂ T] {n : ℕ} (e : Fin (n+1) ≃ Option (Fin n))
    (f : MvPolynomial (Fin n) A →ₐ[ℂ] T) (P : PrimeSpectrum (MvPolynomial (Fin n) A))
    (s : Set (Fin n)) (centre : P.asIdeal=(maximalIdeal A).map C ⊔ Ideal.span (X '' s))
    (pres : fibreBoundaryPresentsStalk f.toRingHom P) :
    ∃ Q : PrimeSpectrum (MvPolynomial (Fin (n+1)) A),
      Q.asIdeal=(maximalIdeal A).map C ⊔ Ideal.span (X '' {i | (e i).elim True (·∈s)}) ∧
        fibreBoundaryPresentsStalk (fibreBoundarySplitMap e f).toRingHom Q := by
  classical
  let B := MvPolynomial (Fin n) A
  let E := (renameEquiv A e).trans (optionEquivLeft A (Fin n))
  obtain ⟨R, cen, hR⟩ := polynomialStalk f.toRingHom P pres
  refine ⟨PrimeSpectrum.comap E.toRingHom R,?_,equivStalk E.toRingEquiv _ R hR⟩
  let u := {i : Fin (n+1) | (e i).elim True (·∈s)}
  let J : Ideal (MvPolynomial (Fin (n+1)) A) := (maximalIdeal A).map C ⊔ Ideal.span (X '' u)
  have cf : E.toRingHom.comp C=(Polynomial.C : B →+* Polynomial B).comp C := by
    ext1 a
    simp [E,renameEquiv_apply,optionEquivLeft_C]
  have vars : E '' (X '' u) = {Polynomial.X} ∪ Polynomial.C '' (X '' s) := by
    ext t
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      cases h : e i with
      | none => exact Or.inl (by simp [E,renameEquiv_apply,h,optionEquivLeft_X_none])
      | some j =>
        exact Or.inr ⟨X j,⟨j,by simpa [u,h] using hi,rfl⟩,by simp [E,renameEquiv_apply,h,optionEquivLeft_X_some]⟩
    · rintro (ht | ⟨_,⟨j,hj,rfl⟩,rfl⟩)
      · subst t
        exact ⟨X (e.symm none),⟨_,by simp [u],rfl⟩,by simp [E,renameEquiv_apply,optionEquivLeft_X_none]⟩
      · exact ⟨X (e.symm (some j)),⟨_,by simp [u,hj],rfl⟩,by simp [E,renameEquiv_apply,optionEquivLeft_X_some]⟩
  have image : J.map E.toRingHom=R.asIdeal := by
    dsimp only [J]
    rw [Ideal.map_sup,Ideal.map_map,cf,←Ideal.map_map,Ideal.map_span,cen,centre,Ideal.map_sup,Ideal.map_span]
    change _ ⊔ Ideal.span (E '' (X '' u))=_
    rw [vars,Ideal.span_union]
    ac_rfl
  change R.asIdeal.comap E.toRingHom=J
  rw [←image,Ideal.comap_map_of_bijective E.toRingHom E.bijective]

/-- Once all supported coordinates have been removed, the remaining
independent ratios give the generic opposite stalk. -/
theorem fibreBoundarySplitRatioStalk (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℂ A] (n : ℕ) :
    let P : PrimeSpectrum (MvPolynomial (Fin n) A) := ⟨fibreBoundaryOppositePrime A (Fin n),inferInstance⟩
    let R := Localization.AtPrime P.asIdeal
    P.asIdeal=(maximalIdeal A).map C ⊔ Ideal.span (X '' (∅ : Set (Fin n))) ∧
      fibreBoundaryPresentsStalk (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) A) R).toRingHom P := by
  intro P R
  constructor
  · simp [P,fibreBoundaryOppositePrime,MvPolynomial.ker_map,IsLocalRing.ker_residue]
  · have loc : IsLocalization.AtPrime R P.asIdeal := inferInstance
    exact loc.toIsLocalizationMap

/-- Index the coordinates of an affine chart by a prescribed list of all
nonpivot labels. The equality keeps their original projective indices. -/
theorem fibreBoundarySplitLabels {n : ℕ} (q : Fin (n+2)) (lab : Option (Fin n) ↪ Fin (n+2))
    (off : ∀ i,lab i≠q) : ∃ e : Fin (n+1) ≃ Option (Fin n), ∀ i,q.succAbove i=lab (e i) := by
  let b (i : Option (Fin n)) := (finSuccAboveEquiv q).symm ⟨lab i,off i⟩
  have inj : Function.Injective b := fun i j h =>
    lab.injective (congrArg Subtype.val ((finSuccAboveEquiv q).symm.injective h))
  let E := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨inj,by simp⟩)
  refine ⟨E.symm,fun i => ?_⟩
  have eqn : b (E.symm i)=i := E.apply_symm_apply i
  calc
    q.succAbove i = q.succAbove (b (E.symm i)) := congrArg q.succAbove eqn.symm
    _ = _ := congrArg Subtype.val ((finSuccAboveEquiv q).apply_symm_apply ⟨lab (E.symm i),off _⟩)

/-- Append one distinguished support index to the complementary coordinates. -/
def fibreBoundarySupportLabel {α β : Type} (p : β) (ι : α ↪ β) (off : p∉Set.range ι) :
    Option α ↪ β where
  toFun := fun i => i.elim p ι
  inj' := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (off ⟨j,h.symm⟩).elim
    · exact (off ⟨i,h⟩).elim
    · exact congrArg some (ι.injective h)

/-- Compare a dehomogenized opposite block by checking the pivot and each
remaining coordinate at its original label. -/
theorem fibreBoundarySplitTuple {A U : Type} [CommRing A] [Algebra ℂ A] [CommRing U] [Algebra ℂ U]
    {n : ℕ} (F : MvPolynomial (Fin n) A →ₐ[ℂ] U) (q : Fin (n+1)) (y : Fin (n+1) → U)
    (pivot : y q=1) (other : ∀ i,F (X i)=y (q.succAbove i)) :
    F ∘ q.insertNth 1 X=y := by
  funext z
  cases z using Fin.succAboveCases q with
  | x => simpa only [Function.comp_apply,Fin.insertNth_apply_same,map_one] using pivot.symm
  | p i => simpa only [Function.comp_apply,Fin.insertNth_apply_succAbove] using other i

end
end SquareFreeQuintic
