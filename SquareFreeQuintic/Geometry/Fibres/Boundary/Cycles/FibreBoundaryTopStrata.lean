/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryStratumKernels
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryNonzeroPencil
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidencePencil

/-! Top-dimensional boundary points of the three actual incidence equations. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- For either projected surface, every field-valued generic boundary
point of dimension at least three has exactly the prime ideal of a
coordinate vertex times its complementary three-space, or a contained
coordinate line times its complementary plane. All charts are allowed. -/
theorem fibreBoundaryTopIncidenceStrata {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (D : Branch K) (x : Fin 5 → K) (d : ℕ) (side : (x=D.a ∧ d=2) ∨ (x=D.b ∧ d=1))
    (e : ℕ) (surface : projectedDegree x 2 e) (y z : Fin 5 → E) (p q : Fin 5)
    (spec : fibreBoundaryBaseSpecialization x p y) (unit : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) = ⊤)
    (inc : fibreBoundaryIncidenceAt D.θ y z d=⊥) (boundary : ∃ i,y i=0 ∨ z i=0) :
    let S := fibreBoundaryLiveSupport y
    let T := fibreBoundaryLiveSupport z
    let v := fibreBoundaryPairChart y z p q
    Algebra.trdeg ℂ E ≤ 3 ∧ (3 ≤ Algebra.trdeg ℂ E →
      T=Sᶜ ∧ (S.card=1 ∨ S.card=2) ∧ AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q) ∧
      fibreBoundaryContainsAt x p {i : Fin 4 | y (p.succAbove i)=0} ∧
      RingHom.ker (aeval (R := ℂ) v).toRingHom = Ideal.span (X '' {i | v i=0})) := by
  intro S T v
  have units (i) : x i≠0 := side.elim (fun eqn => eqn.1 ▸ (D.unitCoords i).1) (fun eqn => eqn.1 ▸ (D.unitCoords i).2)
  let h := if d=2 then 1 else 2
  have orient : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2) := by
    rcases side with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have pos : 0<d ∧ 0<h := by rcases orient with ⟨hd,hh⟩ | ⟨hd,hh⟩ <;> omega
  by_cases zero : ∀ i,y i=0 ∨ z i=0
  · obtain ⟨upper,top⟩ := fibreBoundaryZeroProductStrata x p units e surface y z spec q unit gen zero
    refine ⟨upper,fun dim => ?_⟩
    obtain ⟨comp,size,ind⟩ := top dim
    exact ⟨comp,size,ind,fibreBoundaryStratumKernels x p y z q spec ind⟩
  · push Not at zero
    obtain ⟨k,yk,zk⟩ := zero
    obtain ⟨a,b,rows⟩ := (fibreBoundaryIncidencePencil D.θ D.distinct y z d h orient).mp inc
    obtain ⟨j,van⟩ := boundary
    have dead : y j^d*z j^h=0 := by rcases van with zero|zero <;> simp [zero,pos.1.ne',pos.2.ne']
    have small := fibreBoundaryNonzeroPencilRank x p units e surface y z spec q unit gen D.θ D.distinct d h
      pos.1 pos.2 a b rows j dead ⟨k,mul_ne_zero (pow_ne_zero _ yk) (pow_ne_zero _ zk)⟩
    exact ⟨small.trans (by norm_num),fun dim => False.elim ((by norm_num : ¬(3:Cardinal)≤2) (dim.trans small))⟩

end
end SquareFreeQuintic
