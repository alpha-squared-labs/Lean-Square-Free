/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryAffinePrimes
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryNonzeroPencil
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryProjective

/-! Dimension and dominance of the all-nonzero open part of the incidence product. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section

/-- On the nonvanishing base chart the opposite coordinates are
algebraic over a single pencil parameter. -/
theorem fibreBoundaryOpenPencilRank {E : Type} [Field E] [Algebra ℂ E]
    (y z : Fin 5 → E) (ny : ∀ i,y i≠0) (q : Fin 5) (unit : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z)=⊤)
    (θ : Fin 5 → ℂ) (d h : ℕ) (hh : 0<h) (a b : E)
    (rows : ∀ i,y i^d*z i^h=a+algebraMap ℂ E (θ i)*b) :
    Algebra.trdeg ℂ E ≤ Algebra.trdeg ℂ (blockField y)+1 := by
  let F := blockField y
  let L := IntermediateField.adjoin F {b}
  let T := L.restrictScalars ℂ
  have base (i) : y i∈T := L.algebraMap_mem (⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩:F)
  have bm : b∈T := IntermediateField.mem_adjoin_simple_self F b
  have am : a∈T := by
    have eqn : a=y q^d-algebraMap ℂ E (θ q)*b := by
      have row := rows q
      rw [unit,one_pow,mul_one] at row
      linear_combination -row
    exact eqn ▸ T.sub_mem (pow_mem (base q) _) (T.mul_mem (T.algebraMap_mem _) bm)
  have powers (i) : z i^h∈T := by
    have eqn : z i^h=(a+algebraMap ℂ E (θ i)*b)/y i^d :=
      (eq_div_iff (pow_ne_zero _ (ny i))).mpr ((mul_comm ..).trans (rows i))
    exact eqn ▸ T.div_mem (T.add_mem am (T.mul_mem (T.algebraMap_mem _) bm)) (pow_mem (base i) _)
  have rank := rankOfPowers y z gen h hh T base powers
  change Algebra.trdeg ℂ E=Algebra.trdeg ℂ L at rank
  have : FaithfulSMul F L := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F L).injective
  have : FaithfulSMul ℂ F := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ F).injective
  rw [rank,←trdeg_add_eq ℂ F]
  exact add_le_add le_rfl (simpleTrdeg (F := F) b)

/-- Every prime of the full incidence chart of either actual projected
surface has dimension at most three. A three-dimensional prime meeting
the all-nonzero locus induces exactly the generic base kernel. -/
theorem fibreBoundaryAffineIncidenceDimension {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1))
    (e : ℕ) (surface : projectedDegree x 2 e) (p q : Fin 5) (idx : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (P : Ideal (MvPolynomial (Fin 8) ℂ)) [P.IsPrime]
    (liesOn : fibreBoundaryAffineIncidenceIdeal x D.θ p q d idx ≤ P) :
    let Y := fibreBoundaryAffineBlock p (idx ∘ Sum.inl)
    let y := aeval (genericPoint P) ∘ Y
    affineDimension P≤3 ∧ ((∀ i,Y i∉P) → 3≤affineDimension P →
      RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom =
        RingHom.ker (aeval (R := ℂ) (y ∘ p.succAbove)).toRingHom) := by
  classical
  intro Y y
  let E := FractionRing (MvPolynomial (Fin 8) ℂ ⧸ P)
  let Z := fibreBoundaryAffineBlock q (idx ∘ Sum.inr)
  let z := aeval (genericPoint P) ∘ Z
  by_cases nonzero : ∀ i,Y i∉P
  · obtain ⟨spec,zq,gen,inc⟩ := fibreBoundaryAffineGenericCoordinates x D.θ d p q idx P liesOn
    have ny (i) : y i≠0 := mt (aeval_genericPoint_eq_zero_iff P _).mp (nonzero i)
    let h := if d=2 then 1 else 2
    have orient : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2) := by rcases side with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    have hh : 0<h := by rcases orient with ⟨_,hh⟩ | ⟨_,hh⟩ <;> omega
    obtain ⟨a,b,rows⟩ := (fibreBoundaryIncidencePencil D.θ D.distinct y z d h orient).mp inc
    have rel := fibreBoundaryOpenPencilRank y z ny q zq gen D.θ d h hh a b rows
    obtain ⟨upper,strict⟩ := fibreBoundaryProperSpecializationRank x p e surface y spec
    rw [gridParentDimension P] at rel
    refine ⟨by exact_mod_cast rel.trans (add_le_add upper (le_refl 1)),fun _ high => ?_⟩
    by_contra ne
    have small : (affineDimension P:Cardinal)≤2 := rel.trans ((add_le_add (strict ne) (le_refl 1)).trans_eq one_add_one_eq_two)
    have : affineDimension P≤2 := by exact_mod_cast small
    omega
  · obtain ⟨i,hi⟩ := not_forall.mp nonzero
    have boundary : ∃ i,Y i∈P ∨ Z i∈P := ⟨i,Or.inl (not_not.mp hi)⟩
    exact ⟨(fibreBoundaryAffineBoundaryPrimes D x d side e surface p q idx P liesOn boundary).1,
      fun all => (nonzero all).elim⟩

end
end SquareFreeQuintic
