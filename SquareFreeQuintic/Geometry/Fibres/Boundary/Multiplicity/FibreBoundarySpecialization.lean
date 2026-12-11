/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundarySurfaceChart
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension

/-! Specialization to a coordinate hyperplane on either projected surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section

/-- The normalized tuple y belongs to the base surface on the chart with
pivot p, as tested by the full affine evaluation kernel of its generic point. -/
def fibreBoundaryBaseSpecialization {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (y : Fin 5 → E) : Prop :=
  y p=1 ∧ RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
    RingHom.ker (aeval (y ∘ p.succAbove) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] E).toRingHom

/-- Every proper specialization of a projected surface has dimension at
most one. Equality of the two chart kernels is therefore forced whenever
the specialized base still has dimension two. -/
theorem fibreBoundaryProperSpecializationRank {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (y : Fin 5 → E) (spec : fibreBoundaryBaseSpecialization x p y) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let J := RingHom.ker (aeval (R := ℂ) (y ∘ p.succAbove)).toRingHom
    Algebra.trdeg ℂ (blockField y) ≤ 2 ∧ (I≠J → Algebra.trdeg ℂ (blockField y) ≤ 1) := by
  dsimp only
  let g := fibreBoundaryBaseEvaluation x p
  let I := RingHom.ker g.toRingHom
  let A := MvPolynomial (Fin 4) ℂ ⧸ I
  let ψ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] E := aeval (y ∘ p.succAbove)
  let f : A →ₐ[ℂ] ψ.range := Ideal.Quotient.liftₐ I ψ.rangeRestrict (fun z hz => Subtype.ext (spec.2 hz))
  have surj : Function.Surjective f := fun z => by
    obtain ⟨v,hv⟩ := ψ.rangeRestrict_surjective z
    exact ⟨Ideal.Quotient.mk I v,hv⟩
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have bound : Algebra.trdeg ℂ A ≤ 2 := (trdeg_le_of_injective (Ideal.kerLiftAlg g)
    (Ideal.kerLiftAlg_injective _)).trans (by simpa using surface.1.le)
  have eqn : ψ.range = Algebra.adjoin ℂ (Set.range y) := by
    rw [show ψ.range = _ from aeval_range (R := ℂ) (f := y ∘ p.succAbove)]
    refine le_antisymm (Algebra.adjoin_mono (Set.range_comp_subset_range ..)) (Algebra.adjoin_le ?_)
    rintro _ ⟨j,rfl⟩
    by_cases jp : j=p
    · rw [jp,spec.1]; exact one_mem _
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq jp
      exact Algebra.subset_adjoin (Set.mem_range_self k)
  have rank : Algebra.trdeg ℂ (blockField y) = Algebra.trdeg ℂ ψ.range := by
    have : FaithfulSMul ℂ (Algebra.adjoin ℂ (Set.range y)) := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ _).injective
    rw [eqn,blockField,←trdeg_add_eq ℂ (Algebra.adjoin ℂ (Set.range y)),trdeg_eq_zero (R := Algebra.adjoin ℂ (Set.range y)),add_zero]
  rw [rank]
  refine ⟨(trdeg_le_of_surjective f surj).trans bound,?_⟩
  intro ne
  obtain ⟨v,van,live⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne spec.2 ne)
  exact specializationRank f surj (Ideal.Quotient.mk I v) (mt Ideal.Quotient.eq_zero_iff_mem.mp live)
    (Subtype.ext van) 1 (by simpa only [one_add_one_eq_two] using bound)

/-- A specialization has base dimension at most two, and the dimension
drops to at most one if a generically nonzero coordinate vanishes. -/
theorem fibreBoundaryBaseSpecializationRank {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (units : ∀ i,x i≠0) (e : ℕ) (surface : projectedDegree x 2 e)
    (y : Fin 5 → E) (spec : fibreBoundaryBaseSpecialization x p y) :
    Algebra.trdeg ℂ (blockField y) ≤ 2 ∧ ((∃ j,y j=0) → Algebra.trdeg ℂ (blockField y) ≤ 1) := by
  obtain ⟨bound,strict⟩ := fibreBoundaryProperSpecializationRank x p e surface y spec
  refine ⟨bound,?_⟩
  rintro ⟨j,z⟩
  have jp : j≠p := fun eqn => one_ne_zero ((spec.1).symm.trans (eqn ▸ z))
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq jp
  apply strict
  intro same
  have killed : X k ∈ RingHom.ker (aeval (R := ℂ) (y ∘ p.succAbove)).toRingHom := by
    change aeval _ (X k)=0
    simpa only [aeval_X,Function.comp_apply] using z
  rw [←same] at killed
  have val : fibreBoundaryBaseEvaluation x p (X k)=0 := killed
  have zero := congrArg Subtype.val val
  simp only [fibreBoundaryBaseEvaluation,aeval_X,IntermediateField.coe_div,ZeroMemClass.coe_zero] at zero
  exact div_ne_zero (units _) (units _) zero

end
end SquareFreeQuintic
