/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSliceLength
public import Mathlib.Algebra.MvPolynomial.Equiv
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

/-! The normal section in the four affine coordinates of a pivot. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "Normal" => MvPolynomial (Fin 3) ℂ
local notation "Pivot" => MvPolynomial (Fin 4) ℂ
local notation "Family" => MvPolynomial (Fin 3) (Polynomial ℂ)

private def longitudinal {n : ℕ} (k : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
  (renameEquiv ℂ (finSuccEquiv' k)).trans (optionEquivLeft ℂ (Fin n))

private def interchange : Polynomial Normal ≃ₐ[ℂ] Family :=
  (optionEquivLeft ℂ (Fin 3)).symm.trans (optionEquivRight ℂ (Fin 3))

private theorem interchange_C (f : Normal) :
    interchange (Polynomial.C f) = MvPolynomial.map Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [interchange,optionEquivLeft_symm_C_C]
  | add f g hf hg => simp [map_add,hf,hg]
  | mul_X f j hf =>
    have x : interchange (Polynomial.C (X j)) = X j := by
      simp [interchange,optionEquivLeft_symm_C_X]
    simp [map_mul,hf,x]

/-- Write the pivot coordinates as three normal coordinates and one
line parameter t. The old free coordinate is t+B in the new chart. -/
def fibreCentrePivotChart (k : Fin 4) (B : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
  (((renameEquiv ℂ (finSuccEquiv' k)).trans (optionEquivLeft ℂ (Fin 3))).trans
    ((Polynomial.algEquivAevalXAddC B).restrictScalars ℂ)).trans
      ((optionEquivLeft ℂ (Fin 3)).symm.trans (optionEquivRight ℂ (Fin 3)))

private theorem longitudinal_normal {n : ℕ} (k : Fin (n+1)) (j : Fin n) :
    longitudinal k (X (k.succAbove j)) = Polynomial.C (X j) := by
  simp [longitudinal,renameEquiv_apply,optionEquivLeft_X_some]

private theorem longitudinal_free {n : ℕ} (k : Fin (n+1)) : longitudinal k (X k) = Polynomial.X := by
  simp [longitudinal,renameEquiv_apply,optionEquivLeft_X_none]

/-- Images of all four actual affine coordinates in the tilted chart. -/
theorem fibreCentrePivotCoordinates (k : Fin 4) (B : Normal) :
    fibreCentrePivotChart k B (X k) = C Polynomial.X + MvPolynomial.map Polynomial.C B ∧
    ∀ j, fibreCentrePivotChart k B (X (k.succAbove j)) = X j := by
  constructor
  · change interchange (Polynomial.algEquivAevalXAddC B (longitudinal k (X k)))=_
    rw [longitudinal_free,Polynomial.algEquivAevalXAddC_apply,Polynomial.aeval_X,map_add,interchange_C]
    simp [interchange,optionEquivLeft_symm_X]
  · intro j
    change interchange (Polynomial.algEquivAevalXAddC B (longitudinal k (X (k.succAbove j))))=_
    rw [longitudinal_normal,Polynomial.algEquivAevalXAddC_apply,Polynomial.aeval_C,Polynomial.algebraMap_eq,interchange_C,map_X]

/-- Tilting the slicing hyperplane preserves the ideal of the whole
coordinate line, including its generic point. -/
theorem fibreCentrePivotNormalIdeal (k : Fin 4) (B : Normal) :
    (Ideal.span ((X : Fin 4 → Pivot) '' {i | i ≠ k})).map (fibreCentrePivotChart k B).toRingHom =
      fibreCentreOrigin 3 (Polynomial ℂ) := by
  rw [Ideal.map_span,fibreCentreOrigin,Set.image_image]
  congr 1
  ext f
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i≠k from hi)
    exact ⟨j,(fibreCentrePivotCoordinates k B).2 j |>.symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,k.succAbove_ne j,(fibreCentrePivotCoordinates k B).2 j⟩

/-- Transport of the exact Samuel weight at a prime of the quotient
when the equation ideal and the coordinate-line ideal are both moved. -/
private theorem moveWeight {A B : Type} [CommRing A] [CommRing B] (E : A ≃+* B)
    (I : Ideal A) (p : PrimeSpectrum (A ⧸ I)) (m : ℕ)
    (old : fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 1 m) :
    ∃ q : PrimeSpectrum (B ⧸ I.map E.toRingHom),
      q.asIdeal.comap (Ideal.Quotient.mk _) = (p.asIdeal.comap (Ideal.Quotient.mk I)).map E.toRingHom ∧
      fibreBoundaryLocalSamuelWeight (Localization.AtPrime q.asIdeal) 1 m := by
  let g := Ideal.quotientEquiv I (I.map E.toRingHom) E rfl
  let q := PrimeSpectrum.comap g.symm.toRingHom p
  have back : p.asIdeal = q.asIdeal.comap g := by
    ext a; change a∈p.asIdeal ↔ g.symm (g a)∈p.asIdeal; rw [g.symm_apply_apply]
  refine ⟨q,?_,?_⟩
  · ext a
    change g.symm (Ideal.Quotient.mk _ a) ∈ p.asIdeal ↔ _
    change Ideal.Quotient.mk I (E.symm a) ∈ p.asIdeal ↔ _
    exact Ideal.symm_apply_mem_of_equiv_iff (I := p.asIdeal.comap (Ideal.Quotient.mk I)) (f := E)
  · have lengths (n : ℕ) := localPowerTransport g p q back n
    unfold fibreBoundaryLocalSamuelWeight at old ⊢
    simpa only [←lengths] using old

/-- The affine equation x_k=B in the pivot chart. The remaining coordinates
keep their original order away from k. -/
def fibreCentrePivotSection {n : ℕ} (k : Fin (n+1)) (B : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  ((Polynomial.aeval B : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[(MvPolynomial (Fin n) ℂ)] (MvPolynomial (Fin n) ℂ)).restrictScalars ℂ).comp
    ((renameEquiv ℂ (finSuccEquiv' k)).trans (optionEquivLeft ℂ (Fin n))).toAlgHom

private theorem section_free {n : ℕ} (k : Fin (n+1)) (B : MvPolynomial (Fin n) ℂ) : fibreCentrePivotSection k B (X k)=B := by
  change Polynomial.aeval B (longitudinal k (X k))=_
  rw [longitudinal_free,Polynomial.aeval_X]

private theorem section_normal {n : ℕ} (k : Fin (n+1)) (B : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    fibreCentrePivotSection k B (X (k.succAbove j))=X j := by
  change Polynomial.aeval B (longitudinal k (X (k.succAbove j)))=_
  rw [longitudinal_normal,Polynomial.aeval_C]; rfl

private theorem section_rename {n : ℕ} (k : Fin (n+1)) (B F : MvPolynomial (Fin n) ℂ) :
    fibreCentrePivotSection k B (rename k.succAbove F)=F := by
  have h : (fibreCentrePivotSection k B).comp (rename k.succAbove) = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    ext j : 1; simpa using section_normal k B j
  exact DFunLike.congr_fun h F

private theorem section_specialize (k : Fin 4) (B : Normal) :
    (MvPolynomial.map Polynomial.constantCoeff).comp (fibreCentrePivotChart k B).toRingHom =
      (fibreCentrePivotSection k B).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map Polynomial.constantCoeff (fibreCentrePivotChart k B (algebraMap ℂ Pivot a))=_
    rw [AlgEquiv.commutes]
    change MvPolynomial.map Polynomial.constantCoeff (C (Polynomial.C a))=fibreCentrePivotSection k B (algebraMap ℂ Pivot a)
    rw [AlgHom.commutes,map_C]; simp [Polynomial.constantCoeff_apply,algebraMap_eq]
  · intro i
    by_cases h : i=k
    · subst i
      change MvPolynomial.map Polynomial.constantCoeff (fibreCentrePivotChart k B (X k))=_
      change _ = fibreCentrePivotSection k B (X k)
      rw [(fibreCentrePivotCoordinates k B).1,map_add,map_C,MvPolynomial.map_map,section_free]
      simp [Polynomial.constantCoeff_apply,MvPolynomial.map_id,show Polynomial.constantCoeff.comp (Polynomial.C : ℂ →+* Polynomial ℂ) = RingHom.id ℂ from RingHom.ext (by simp)]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
      change MvPolynomial.map Polynomial.constantCoeff (fibreCentrePivotChart k B (X _))=_
      rw [(fibreCentrePivotCoordinates k B).2,map_X]
      exact (section_normal k B j).symm

/-- The one-dimensional Samuel weight attached to the actual pivot
bounds the local length after the first equation x_k=B and a second
equation through the normal origin. -/
theorem fibreCentrePivotPointLength {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (B L : Normal) (through : L∈fibreCentreOrigin 3 ℂ) :
    (m:ℕ∞) ≤ coneLocalQuotientLength
      ((RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom).map (fibreCentrePivotSection k B).toRingHom ⊔
        Ideal.span {L}) (fibreCentreOriginPoint 3 ℂ) := by
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
  let J := Ideal.span ((X : Fin 4 → Pivot) '' {a | a ≠ k})
  by_cases contains : I≤J
  · let E := (fibreCentrePivotChart k B).toRingEquiv
    let p : PrimeSpectrum (Pivot ⧸ I) := ⟨J.map (Ideal.Quotient.mk I),(fibreBoundaryChartStratum I _ contains).1⟩
    obtain ⟨q,eqn,w⟩ := moveWeight E I p m (weight.1 contains)
    have contracted : p.asIdeal.comap (Ideal.Quotient.mk I)=J := by
      rw [show p.asIdeal = J.map (Ideal.Quotient.mk I) from rfl,Ideal.comap_map_of_surjective _
        Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr contains]
    rw [contracted] at eqn
    let : Algebra (Polynomial ℂ) ℂ := Polynomial.constantCoeff.toAlgebra
    have lower := fibreCentreLineSectionLength (I.map E.toRingHom) q
      (eqn.trans (fibreCentrePivotNormalIdeal k B)) m w L through
    change _ ≤ coneLocalQuotientLength
      ((I.map E.toRingHom).map (MvPolynomial.map Polynomial.constantCoeff) ⊔ Ideal.span {L}) _ at lower
    rwa [Ideal.map_map,show (MvPolynomial.map Polynomial.constantCoeff).comp E.toRingHom = _ from
      section_specialize k B] at lower
  · rw [weight.2 contains]; exact bot_le

private theorem longitudinal_rename {n : ℕ} (k : Fin (n+1)) (F : MvPolynomial (Fin n) ℂ) :
    longitudinal k (rename k.succAbove F) = Polynomial.C F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [longitudinal,optionEquivLeft_C]
  | add a b ha hb => simp [ha,hb]
  | mul_X a j ha => simp [ha,longitudinal_normal]

/-- The section map is surjective, with precisely the one displayed
equation as kernel. -/
theorem fibreCentrePivotSectionKernel {n : ℕ} (k : Fin (n+1)) (B : MvPolynomial (Fin n) ℂ) :
    Function.Surjective (fibreCentrePivotSection k B) ∧
    RingHom.ker (fibreCentrePivotSection k B).toRingHom =
      Ideal.span {X k - rename k.succAbove B} := by
  refine ⟨fun F => ⟨_,section_rename k B F⟩,?_⟩
  let E := (longitudinal k).toRingEquiv
  change RingHom.ker ((Polynomial.evalRingHom B).comp E.toRingHom) = _
  rw [←RingHom.comap_ker,Polynomial.ker_evalRingHom]
  have pull (J : Ideal (Polynomial (MvPolynomial (Fin n) ℂ))) : J.comap E.toRingHom = J.map E.symm.toRingHom :=
    (Ideal.map_symm E).symm
  rw [pull,Ideal.map_span,Set.image_singleton]
  have h : E (X k - rename k.succAbove B) = Polynomial.X - Polynomial.C B := by
    rw [map_sub]; exact congrArg₂ _ (longitudinal_free k) (longitudinal_rename k B)
  rw [←h]; simp

/-- In the original four-coordinate chart the local length of the two
cuts x_k-B=F=0 at their point on the coordinate line is at least the
pivot weight. Distinct choices of B and F can be made on each line. -/
theorem fibreCentrePivotIntersection {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (B : Normal) (F : Pivot) (through : fibreCentrePivotSection k B F∈fibreCentreOrigin 3 ℂ) :
    (m:ℕ∞) ≤ coneLocalQuotientLength
      (RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom ⊔ Ideal.span {X k - rename k.succAbove B,F})
      (PrimeSpectrum.comap (fibreCentrePivotSection k B).toRingHom (fibreCentreOriginPoint 3 ℂ)) := by
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
  let φ := (fibreCentrePivotSection k B).toRingHom
  obtain ⟨sur,ker⟩ := fibreCentrePivotSectionKernel k B
  have eqn := fibreBoundaryQuotientLocalLength φ sur (fibreCentreOriginPoint 3 ℂ) (I ⊔ Ideal.span {F})
  rw [show RingHom.ker φ = _ from ker,Ideal.map_sup,Ideal.map_span,Set.image_singleton] at eqn
  rw [Ideal.span_insert,sup_left_comm,eqn]
  exact fibreCentrePivotPointLength x i k m weight B _ through

end
end SquareFreeQuintic
