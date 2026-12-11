/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySplitWeights
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-! The two surface-base volume estimates and the curve-base self-intersection
bound, uniformly in the universe of the branch function field. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

private theorem branchSmall {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) : Small.{0} K := by
  let x := Sum.elim D.a D.b
  let eval := MvPolynomial.aeval (R := ℂ) x
  apply small_of_surjective (f := fun z : BiPoly 5 × BiPoly 5 => eval z.1 / eval z.2)
  intro y
  have gen : IntermediateField.adjoin ℂ (Set.range x)=⊤ := by
    change IntermediateField.adjoin ℂ (Set.range (Sum.elim D.a D.b)) = ⊤
    rw [Set.Sum.elim_range,D.generated]
  obtain ⟨f,g,h⟩ := (IntermediateField.mem_adjoin_range_iff ℂ x y).mp (by rw [gen]; trivial)
  exact ⟨(f,g),h.symm⟩

private def transportBranch {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (D : Branch K) (e : K ≃ₐ[ℂ] L) : Branch L where
  f := D.f
  quintic := D.quintic
  θ := D.θ
  distinct := D.distinct
  roots := D.roots
  a := e ∘ D.a
  b := e ∘ D.b
  n := e D.n
  unitCoords i := ⟨(map_ne_zero_iff e e.injective).2 (D.unitCoords i).1,(map_ne_zero_iff e e.injective).2 (D.unitCoords i).2⟩
  normalized := by simp [D.normalized.1,D.normalized.2]
  incidence i := by simpa using congrArg e (D.incidence i)
  generated := by
    rw [Set.range_comp,Set.range_comp,←Set.image_union]
    change IntermediateField.adjoin ℂ (e.toAlgHom '' (Set.range D.a ∪ Set.range D.b)) = ⊤
    rw [←IntermediateField.adjoin_map,D.generated]
    exact (IntermediateField.map_top _).trans e.fieldRange_eq_top
  descent σ := by
    obtain ⟨π,τ,constants,hn,h⟩ := D.descent σ
    refine ⟨π,(e.symm.toRingEquiv.trans τ).trans e.toRingEquiv,fun z => ?_,by simp [hn],fun i => ?_⟩
    · simp [constants]
    · exact ⟨(h i).1,by simp [(h i).2.1],by simp [(h i).2.2]⟩

private theorem trdegTransport {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (e : K ≃ₐ[ℂ] L) (r : ℕ) (h : Algebra.trdeg ℂ K=r) : Algebra.trdeg ℂ L=r := by
  apply Cardinal.lift_inj.mp
  simpa only [h,Cardinal.lift_natCast] using e.lift_trdeg_eq.symm

private theorem projectedTransport {K L : Type*} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    (e : K ≃ₐ[ℂ] L) (x : Fin 5 → K) {k d : ℕ} (h : projectedDegree x k d) : projectedDegree (e ∘ x) k d := by
  have same : (blockField x).map e.toAlgHom=blockField (e ∘ x) := by
    rw [blockField,IntermediateField.adjoin_map,blockField,Set.range_comp]; rfl
  let E := ((blockField x).equivMap e.toAlgHom).trans (IntermediateField.equivOfEq same)
  refine ⟨trdegTransport E k h.1,h.2.congr' (Eventually.of_forall fun n => ?_)⟩
  rw [biHilbertScaledImage e.toAlgHom e.injective x (fun _ => 1) (e ∘ x) (fun _ => 1)
    1 1 one_ne_zero one_ne_zero (by simp) (by simp)]

/-- Volume bounds for threefold projections and the cofactor-curve surface self-intersection. -/
theorem fibreVolumes {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K) (r e : ℕ) (d : ℕ → ℕ) (hD : Algebra.trdeg ℂ K = r)
    (hm : MixedDegrees D r d) (t : ℝ) (ht : 0 < t) :
    let V := mixedVolume r d 1 t
    (r = 3 → projectedDegree D.a 2 e → e*(2*t^3 + 8*t^2 + 3*t) ≤ V) ∧
    (r = 3 → projectedDegree D.b 2 e → e*(1 + 16*t + 24*t^2) ≤ V) ∧
    (r = 2 → projectedDegree D.b 1 e → 2*e ≤ d 0) := by
  let : Small.{0} K := branchSmall D
  let E := (Shrink.algEquiv ℂ K).symm
  let B := transportBranch D E
  have mixed : MixedDegrees B r d := by
    intro a b ha hb
    apply (hm a b ha hb).congr' (Eventually.of_forall fun n => ?_)
    rw [biHilbertScaledImage E.toAlgHom E.injective D.a D.b B.a B.b 1 1 one_ne_zero one_ne_zero
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm)]
  have dim := trdegTransport E r hD
  refine ⟨?_,?_,?_⟩
  · rintro rfl surface
    exact (fibreBoundarySurfaceVolumeBounds B e d dim mixed t ht.le).1 (projectedTransport E D.a surface)
  · rintro rfl surface
    exact (fibreBoundarySurfaceVolumeBounds B e d dim mixed t ht.le).2 (projectedTransport E D.b surface)
  · rintro rfl curve
    exact (cofactorSurfaceVolumeLower D e d hD curve hm).1

end
end SquareFreeQuintic
