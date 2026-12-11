/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreLinearBrackets
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
import Mathlib.Tactic

/-! A common affine chart and transport of the fundamental cycle back to original coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "M" => Matrix (Fin 5) (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

theorem fibreCentreLinearDegree (F : M) (inv : IsUnit F.det) (I : Ideal A) :
    let e := fibreCentreLinearCoordinates F inv
    affineDimension (I.map e.toRingEquiv.toRingHom)=affineDimension I ∧
      affineDegree (I.map e.toRingEquiv.toRingHom)=affineDegree I := by
  intro e
  have h : coordinateHilbert (I.map e.toRingEquiv.toRingHom)=coordinateHilbert I := (fibreCentreLinearHilbert F inv I).2.symm
  simp only [affineDegree,affineDimension,h,and_self]

/-- One invertible frame puts the generic points of all members of a countable
family of homogeneous surface schemes into its zeroth affine chart. -/
theorem fibreCentreCommonLinearFrame {ι : Type} [Countable ι] (I : ι → Ideal A)
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) (dim : ∀ n,affineDimension (I n)=3) :
    ∃ (F : M) (inv : IsUnit F.det),let e := fibreCentreLinearCoordinates F inv
      ∀ n (p : PrimeSpectrum A),(I n).map e.toRingEquiv.toRingHom≤p.asIdeal →
        affineDimension p.asIdeal=3 → X 0∉p.asIdeal := by
  classical
  obtain ⟨z,nz,avoid⟩ := fibreCentreCommonChartForm I hom dim (X 0) (X_ne_zero _)
  let H := (1 : M).updateRow 0 z
  have row : ∑ j,z j • (1 : M) j=z := by ext k; simp [Matrix.one_apply,Finset.sum_apply]
  have d := Matrix.det_updateRow_sum (1 : M) 0 z
  rw [row,Matrix.det_one,smul_eq_mul,mul_one] at d
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr (d ▸ (by simpa using nz : z 0≠0))
  let F := H⁻¹
  let inv := H.isUnit_nonsing_inv_det hu
  let e := fibreCentreLinearCoordinates F inv
  refine ⟨F,inv,?_⟩
  dsimp only
  intro n p sub dp bad
  let q := PrimeSpectrum.comap e.toRingEquiv.toRingHom p
  have mapped : q.asIdeal.map e.toRingEquiv.toRingHom=p.asIdeal := Ideal.map_comap_of_surjective _ e.surjective _
  have dims := (fibreCentreLinearDegree F inv q.asIdeal).1
  rw [mapped] at dims
  apply avoid n q (Ideal.map_le_iff_le_comap.mp sub) (dims.symm.trans dp)
  have eqn : e.symm (X 0)=fibreCentreLinearEquation z := by
    change aeval (fun j => fibreCentreLinearEquation (H⁻¹⁻¹ j)) (X 0)=_
    simp [Matrix.nonsing_inv_nonsing_inv H hu,H]
  change e (fibreCentreLinearEquation z)∈p.asIdeal
  rwa [←eqn,e.apply_symm_apply]

/-- If the Chow limit in transformed coordinates represents the fundamental
cycle with its generic lengths, the original form represents the fundamental
cycle of the original ideal with the same local multiplicities. -/
theorem fibreCentreLinearCycleDescent (F : M) (inv : IsUnit F.det) (J : Ideal A) (Q : Pl) :
    let e := fibreCentreLinearCoordinates F inv
    let H := J.map e.toRingEquiv.toRingHom
    (∃ (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T (fibreCentreBracketPull F Q)),
      (∀ p,p∈T ↔ H≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      ∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength H p.val ∧
        (Z.degree p:ℚ)=affineDegree p.val.asIdeal) →
    ∃ (S : Finset (PrimeSpectrum A)) (Y : FibreCentreSurfaceCycle S Q),
      (∀ p,p∈S ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      ∀ p : S,Y.ideal p=p.val.asIdeal ∧ (Y.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        (Y.degree p:ℚ)=affineDegree p.val.asIdeal := by
  classical
  intro e H ⟨T,Z,top,part⟩
  let φ := e.toRingEquiv.toRingHom
  let emb : PrimeSpectrum A ↪ PrimeSpectrum A := ⟨PrimeSpectrum.comap φ,PrimeSpectrum.comap_injective_of_surjective φ e.surjective⟩
  let S := T.map emb
  let b : T ≃ S := Finset.equivMap emb T
  have mapped (q : PrimeSpectrum A) : (emb q).asIdeal.map φ=q.asIdeal := Ideal.map_comap_of_surjective _ e.surjective _
  have dh (q : PrimeSpectrum A) : affineDimension q.asIdeal=affineDimension (emb q).asIdeal ∧
      affineDegree q.asIdeal=affineDegree (emb q).asIdeal := by
    simpa only [←mapped q] using fibreCentreLinearDegree F inv (emb q).asIdeal
  have topS (p : PrimeSpectrum A) : p∈S ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3 := by
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact ⟨Ideal.map_le_iff_le_comap.mp ((top q).mp hq).1,(dh q).1.symm.trans ((top q).mp hq).2⟩
    · rintro ⟨sub,dim⟩
      let q := PrimeSpectrum.comap e.symm.toRingEquiv.toRingHom p
      have eqn : emb q=p := PrimeSpectrum.ext_iff.mpr (Ideal.comap_of_equiv e.toRingEquiv)
      refine mem_map.mpr ⟨q,(top q).mpr ⟨Ideal.map_le_iff_le_comap.mpr ?_,(dh q).1.trans (eqn ▸ dim)⟩,eqn⟩
      exact (show J≤(emb q).asIdeal by rwa [eqn])
  have label (p : S) : emb (b.symm p).val=p.val := congrArg Subtype.val (b.apply_symm_apply p)
  have ideals (p : S) : (Z.ideal (b.symm p)).map (fibreCentreLinearPull F⁻¹).toRingHom=p.val.asIdeal := by
    rw [(part _).1]
    exact (Ideal.map_symm e.toRingEquiv).trans (congrArg PrimeSpectrum.asIdeal (label p))
  have degs (p : S) : (Z.degree (b.symm p):ℚ)=affineDegree p.val.asIdeal :=
    (part _).2.2.trans ((dh _).2.trans (congrArg (fun q : PrimeSpectrum A => affineDegree q.asIdeal) (label p)))
  have weights (p : S) : (Z.weight (b.symm p):ℕ∞)=coneLocalQuotientLength J p.val := by
    have localEq := fibreBoundaryQuotientLocalLength φ e.surjective (b.symm p).val J
    rw [(RingHom.injective_iff_ker_eq_bot φ).mp e.injective,bot_sup_eq] at localEq
    exact (part _).2.1.trans (localEq.symm.trans (congrArg (coneLocalQuotientLength J) (label p)))
  refine ⟨S,{
    ideal := fun p => p.val.asIdeal
    prime := fun p => p.val.isPrime
    dimension := fun p => ((topS _).mp p.property).2
    homogeneous := ?_
    weight := fun p => Z.weight (b.symm p)
    degree := fun p => Z.degree (b.symm p)
    degree_pos := fun p => Z.degree_pos _
    form := fun p => fibreCentreBracketPull F⁻¹ (Z.form (b.symm p))
    formDegree := fun p => fibreCentreBracketPullDegree _ (Z.formDegree _)
    incidence := ?_
    planeDegree := ?_
    product := ?_
  },topS,fun p => ⟨rfl,weights p,degs p⟩⟩
  · intro p
    rw [←ideals p]
    exact fibreCentreLinearIdealHom F⁻¹ (F.isUnit_nonsing_inv_det inv) _ (Z.homogeneous _)
  · intro p
    rw [←ideals p]
    exact fibreCentreLinearIncidence F⁻¹ (F.isUnit_nonsing_inv_det inv) _ _ (Z.incidence _)
  · intro p o i j _ plane
    have dim := ((topS _).mp p.property).2
    rw [plane] at dim
    exact_mod_cast (degs p).trans ((congrArg affineDegree plane).trans (fibreCentrePlaneParameterDegree o i j dim))
  · obtain ⟨c,nz,hc⟩ := Z.product
    refine ⟨c,nz,fun v w => ?_⟩
    have eqn := hc (F⁻¹ *ᵥ v) (F⁻¹ *ᵥ w)
    change eval (fibreCentreMinors _ _) (fibreCentreBracketPull F Q)=_ at eqn
    rw [fibreCentreBracketPullEval,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv F inv,
      Matrix.one_mulVec,Matrix.one_mulVec] at eqn
    refine eqn.trans (congrArg (c*·) ?_)
    apply Fintype.prod_equiv b
    intro p
    simp only [b.symm_apply_apply]
    exact congrArg (· ^ Z.weight p) (fibreCentreBracketPullEval F⁻¹ (Z.form p) v w).symm

end
end SquareFreeQuintic
