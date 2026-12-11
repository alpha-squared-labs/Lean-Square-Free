/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreChartLimitCycle
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! Invertible linear changes of homogeneous coordinates for the coefficient-limit surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "M" => Matrix (Fin 5) (Fin 5) ℂ

/-- Pull back projective equations by the specified point matrix. -/
def fibreCentreLinearPull (F : M) : A →ₐ[ℂ] A := aeval (fun j => fibreCentreLinearEquation (F j))

theorem fibreCentreLinearPullEval (F : M) (p : A) (v : Fin 5 → ℂ) :
    eval v (fibreCentreLinearPull F p)=eval (F *ᵥ v) p := by
  change aeval v (aeval _ p)=_
  rw [comp_aeval_apply]
  apply congrArg (fun z => aeval (R := ℂ) z p)
  funext i
  simp [fibreCentreLinearEquation,Matrix.mulVec,dotProduct]

theorem fibreCentreLinearPullComp (F H : M) (eqn : F*H=1) : (fibreCentreLinearPull H).comp (fibreCentreLinearPull F)=AlgHom.id ℂ A := by
  ext1 p
  apply MvPolynomial.funext
  intro v
  rw [AlgHom.comp_apply,fibreCentreLinearPullEval,fibreCentreLinearPullEval,Matrix.mulVec_mulVec,eqn,Matrix.one_mulVec]
  rfl

/-- Coordinate equivalence for an invertible change of projective frame. -/
def fibreCentreLinearCoordinates (F : M) (h : IsUnit F.det) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (fibreCentreLinearPull F) (fibreCentreLinearPull F⁻¹)
    (fibreCentreLinearPullComp _ _ (Matrix.nonsing_inv_mul F h)) (fibreCentreLinearPullComp _ _ (Matrix.mul_nonsing_inv F h))

private theorem pullBound (F : M) (p : A) : (fibreCentreLinearPull F p).totalDegree≤p.totalDegree :=
  (totalDegree_aeval_le (D := 1) p (fun i _ => (fibreCentreLinearEquationHom (F i)).totalDegree_le)).trans (mul_one _).le

private theorem pullPieces (F : M) (p : A) (j : ℕ) : homogeneousComponent j (fibreCentreLinearPull F p)=
    fibreCentreLinearPull F (homogeneousComponent j p) :=
  weightedHomogeneousComponent_aeval (w := 1) (v := 1) (fun i => fibreCentreLinearEquationHom (F i)) p j

/-- Taking homogeneous ideal pieces commutes with moving to the new coordinates. -/
theorem fibreCentreLinearIdealHom (F : M) (inv : IsUnit F.det) (I : Ideal A)
    (hom : ∀ f∈I,∀ j,homogeneousComponent j f∈I) :
    let e := fibreCentreLinearCoordinates F inv
    ∀ f∈I.map e.toRingEquiv.toRingHom,∀ j,homogeneousComponent j f∈I.map e.toRingEquiv.toRingHom := by
  intro e f hf j
  obtain ⟨g,hg,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hf
  exact (pullPieces F g j).symm ▸ Ideal.mem_map_of_mem _ (hom _ hg j)

/-- Invertible linear coordinates preserve the whole cumulative Hilbert
function and polynomial, including for nonreduced ideals. -/
theorem fibreCentreLinearHilbert (F : M) (inv : IsUnit F.det) (I : Ideal A) :
    let e := fibreCentreLinearCoordinates F inv; let J := I.map e.toRingEquiv.toRingHom
    (∀ n,fibreCentreHilbert I n=fibreCentreHilbert J n) ∧ coordinateHilbert I=coordinateHilbert J := by
  intro e J
  let q := Ideal.quotientEquivAlg I J e rfl
  let π (U : Ideal A) := Ideal.Quotient.mkₐ ℂ U
  have same (n) : fibreCentreHilbert I n=fibreCentreHilbert J n := by
    let V := (totalSpace n).map (π I).toLinearMap
    let W := (totalSpace n).map (π J).toLinearMap
    have img : V.map q.toLinearMap=W := by
      ext z
      constructor
      · rintro ⟨_,⟨f,small,rfl⟩,rfl⟩
        exact ⟨e f,mem_totalSpace.mpr ((pullBound F f).trans (mem_totalSpace.mp small)),rfl⟩
      · rintro ⟨f,small,rfl⟩
        have within : e.symm f∈totalSpace n := mem_totalSpace.mpr ((pullBound F⁻¹ f).trans (mem_totalSpace.mp small))
        exact ⟨π I (e.symm f),⟨_,within,rfl⟩,show π J (e (e.symm f))=π J f by rw [e.apply_symm_apply]⟩
    exact (Submodule.equivMapOfInjective q.toLinearMap q.injective V).finrank_eq.trans (congrArg (fun W : Submodule ℂ (A ⧸ J) => Module.finrank ℂ W) img)
  refine ⟨same,?_⟩
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually I,coordinateHilbert_eventually J] with n hi hj
  exact hi.symm.trans ((congrArg (fun k : ℕ => (k:ℚ)) (same n)).trans hj)

private theorem pullLimit (F : M) (I : ℕ → Ideal A) {p : A} (mem : p∈fibreCentreCoefficientIdeal I) :
    fibreCentreLinearPull F p∈fibreCentreCoefficientIdeal (fun n => (I n).map (fibreCentreLinearPull F).toRingHom) := by
  obtain ⟨d,V,hd,lim⟩ := mem
  exact ⟨max d p.totalDegree,fun n => fibreCentreLinearPull F (V n),
    fun n => ⟨Ideal.mem_map_of_mem _ (hd n).1,((pullBound F _).trans (hd n).2).trans (le_max_left ..)⟩,
    fun j => fibreCentreCoefficientFunctional ((lcoeff ℂ j).comp (fibreCentreLinearPull F).toLinearMap) V p
      (fun n => (hd n).2.trans (le_max_left ..)) (le_max_right ..) lim⟩

/-- Taking the bounded-degree coefficient limit commutes with the fixed
coordinate change, on the original sequence. -/
theorem fibreCentreLinearLimitIdeal (F : M) (inv : IsUnit F.det) (I : ℕ → Ideal A) :
    let e := fibreCentreLinearCoordinates F inv
    fibreCentreCoefficientIdeal (fun n => (I n).map e.toRingEquiv.toRingHom)=
      (fibreCentreCoefficientIdeal I).map e.toRingEquiv.toRingHom := by
  intro e
  let H (n) := (I n).map e.toRingEquiv.toRingHom
  have back : (fun n => (H n).map e.symm.toRingEquiv.toRingHom)=I := by
    funext n
    change ((I n).map _).map _=I n
    rw [Ideal.map_map,show e.symm.toRingEquiv.toRingHom.comp e.toRingEquiv.toRingHom=RingHom.id A by apply RingHom.ext; exact e.symm_apply_apply,Ideal.map_id]
  apply le_antisymm
  · intro p hp
    have h : e.symm p∈fibreCentreCoefficientIdeal (fun n => (H n).map e.symm.toRingEquiv.toRingHom) := pullLimit F⁻¹ H hp
    rw [back] at h
    exact (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨e.symm p,h,e.apply_symm_apply p⟩
  · rintro f hf
    obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hf
    exact pullLimit F I hp

end
end SquareFreeQuintic
