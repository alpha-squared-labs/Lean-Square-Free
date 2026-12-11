/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
import Mathlib.Tactic

/-! Changing the universe of a branch function field preserves its projections. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

universe u v
variable {K : Type u} {L : Type v} [Field K] [Algebra ℂ K] [Field L] [Algebra ℂ L]

/-- A branch field is generated in the universe of its fixed complex coordinates. -/
theorem branchFieldSmall (D : Branch K) : Small.{0} K := by
  let x := Sum.elim D.a D.b
  let A := BiPoly 5
  let f : A × A → K := fun p => aeval x p.1 / aeval x p.2
  apply small_of_surjective (f := f)
  intro t
  have h : t ∈ IntermediateField.adjoin ℂ (Set.range x) := by
    rw [show Set.range x = _ from Set.Sum.elim_range D.a D.b,D.generated]
    trivial
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_range_iff ℂ x t).mp h
  exact ⟨⟨p,q⟩,eq.symm⟩

/-- Transport the original projective ratios, incidence equation and
descent under a complex algebra equivalence of the function field. -/
def branchOfFieldEquiv (D : Branch K) (e : K ≃ₐ[ℂ] L) : Branch L where
  f := D.f
  quintic := D.quintic
  θ := D.θ
  distinct := D.distinct
  roots := D.roots
  a := e ∘ D.a
  b := e ∘ D.b
  n := e D.n
  unitCoords i := ⟨(map_ne_zero_iff e e.injective).mpr (D.unitCoords i).1,
    (map_ne_zero_iff e e.injective).mpr (D.unitCoords i).2⟩
  normalized := ⟨by simp [D.normalized.1],by simp [D.normalized.2]⟩
  incidence i := by
    simpa only [map_sub,map_mul,map_pow,AlgEquiv.commutes,Function.comp_apply] using congrArg e (D.incidence i)
  generated := by
    rw [Set.range_comp,Set.range_comp,←Set.image_union]
    change IntermediateField.adjoin ℂ (e.toAlgHom '' (Set.range D.a ∪ Set.range D.b)) = ⊤
    rw [←IntermediateField.adjoin_map ℂ _ e.toAlgHom,D.generated,IntermediateField.map_top,e.fieldRange_eq_top]
  descent σ := by
    obtain ⟨π,τ,const,time,c⟩ := D.descent σ
    let v := e.toRingEquiv
    let u := v.symm.trans (τ.trans v)
    refine ⟨π,u,?_,?_,fun i => ⟨(c i).1,?_,?_⟩⟩
    · intro z
      change e (τ (e.symm (algebraMap ℂ L z))) = _
      rw [e.symm.commutes,const,e.commutes]
    · change e (τ (e.symm (e D.n))) = _
      rw [e.symm_apply_apply,time]
    · change e (τ (e.symm (e (D.a i)))) = _
      rw [e.symm_apply_apply,(c i).2.1,map_div₀]
      rfl
    · change e (τ (e.symm (e (D.b i)))) = _
      rw [e.symm_apply_apply,(c i).2.2,map_div₀]
      rfl

private theorem branchFieldEquivTrdeg (e : K ≃ₐ[ℂ] L) (r : ℕ) (dim : Algebra.trdeg ℂ K = r) :
    Algebra.trdeg ℂ L = r := by
  have h := e.lift_trdeg_eq
  rw [dim,Cardinal.lift_natCast] at h
  have lifted : Cardinal.lift.{u} (Algebra.trdeg ℂ L) = Cardinal.lift.{u} (r : Cardinal.{v}) := by
    simpa only [Cardinal.lift_natCast] using h.symm
  exact Cardinal.lift_inj.mp lifted

theorem branchFieldEquivFull (D : Branch K) (e : K ≃ₐ[ℂ] L) {r : ℕ}
    (full : fullProjections D r) : fullProjections (branchOfFieldEquiv D e) r := by
  have block (x : Fin 5 → K) (dim : Algebra.trdeg ℂ (blockField x) = r) :
      Algebra.trdeg ℂ (blockField (e ∘ x)) = r := by
    change Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range (e ∘ x))) = _
    rw [Set.range_comp]
    change Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (e.toAlgHom '' Set.range x)) = _
    rw [←IntermediateField.adjoin_map ℂ _ e.toAlgHom]
    exact branchFieldEquivTrdeg (IntermediateField.equivMap (blockField x) e.toAlgHom) r dim
  refine ⟨branchFieldEquivTrdeg e r full.1,block D.a full.2.1,block D.b full.2.2.1,?_⟩
  change Transcendental ℂ (e D.n)
  apply transcendental_iff_injective.mpr
  intro p q eq
  rw [Polynomial.aeval_algHom_apply e D.n p,Polynomial.aeval_algHom_apply e D.n q] at eq
  exact (transcendental_iff_injective.mp full.2.2.2) (e.injective eq)

theorem branchFieldEquivMixed (D : Branch K) (e : K ≃ₐ[ℂ] L) {r : ℕ} {d : ℕ → ℕ}
    (mixed : MixedDegrees D r d) : MixedDegrees (branchOfFieldEquiv D e) r d := by
  intro a b ha hb
  apply (mixed a b ha hb).congr
  intro n
  have h := biHilbertScaledImage e.toAlgHom e.injective D.a D.b
    (e ∘ D.a) (e ∘ D.b) 1 1 one_ne_zero one_ne_zero
    (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) (a*n) (b*n)
  change (_ : ℝ) * biHilbert D.a D.b (a*n) (b*n) / (n:ℝ)^r =
    (_ : ℝ) * biHilbert (e ∘ D.a) (e ∘ D.b) (a*n) (b*n) / (n:ℝ)^r
  rw [h]

private theorem branchFieldEquivImage (D : Branch K) (e : K ≃ₐ[ℂ] L) {h : ℕ} (I : Fin h ↪ Fin 5) :
    imageIdeal (branchOfFieldEquiv D e) I = imageIdeal D I := by
  let f := coneScaleEval (D.a ∘ I) (D.b ∘ I)
  let g := coneScaleEval ((e ∘ D.a) ∘ I) ((e ∘ D.b) ∘ I)
  let u := MvPolynomial.map (σ := Bool) e.toRingHom
  have eqn : u.comp f = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f,g,u,coneScaleEval,Function.comp_apply]
    · rintro (i|i) <;> simp [f,g,u,coneScaleEval,Function.comp_apply]
  change RingHom.ker g = RingHom.ker f
  rw [←eqn,RingHom.ker_comp_of_injective _ (MvPolynomial.map_injective _ e.injective)]

theorem branchFieldEquivBirational (D : Branch K) (e : K ≃ₐ[ℂ] L)
    {h : ℕ} (I : Fin h ↪ Fin 5) {P : BiPoly h} {l s : ℕ} (row : birationalSection D I P l s) :
    birationalSection (branchOfFieldEquiv D e) I P l s := by
  refine ⟨⟨row.1.1,row.1.2.1,(branchFieldEquivImage D e I).trans row.1.2.2⟩,?_⟩
  let ratios (x : Fin 5 → K) := {z | ∃ i j, z = x (I i)/x (I j)}
  let target (x : Fin 5 → L) := {z | ∃ i j, z = x (I i)/x (I j)}
  have mapped (x : Fin 5 → K) : e '' ratios x = target (e ∘ x) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,j,rfl⟩,rfl⟩
      exact ⟨i,j,map_div₀ e ..⟩
    · rintro ⟨i,j,rfl⟩
      exact ⟨_,⟨i,j,rfl⟩,map_div₀ e ..⟩
  change IntermediateField.adjoin ℂ (target (e ∘ D.a) ∪ target (e ∘ D.b)) = ⊤
  rw [←mapped,←mapped,←Set.image_union]
  change IntermediateField.adjoin ℂ (e.toAlgHom '' (ratios D.a ∪ ratios D.b)) = ⊤
  rw [←IntermediateField.adjoin_map ℂ _ e.toAlgHom]
  change (pairedField D I).map e.toAlgHom = ⊤
  rw [row.2,IntermediateField.map_top,e.fieldRange_eq_top]

end
end SquareFreeQuintic
