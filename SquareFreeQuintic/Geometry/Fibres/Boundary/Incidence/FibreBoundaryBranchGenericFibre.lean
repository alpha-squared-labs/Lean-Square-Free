/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryGenericFibreChart
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryGenericFibreKernel
import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryIncidencePencil

/-! The generic fibre of the original incidence scheme is the given branch. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- Evaluation of the three original equations commutes with extension
of the coordinate ring, for either order of the two blocks. -/
theorem fibreBoundaryIncidenceAtMap {R E : Type} [CommRing R] [CommRing E] [Algebra ℂ R] [Algebra ℂ E]
    (f : R →ₐ[ℂ] E) (θ : Fin 5 → ℂ) (y z : Fin 5 → R) (d : ℕ) :
    (fibreBoundaryIncidenceAt θ y z d).map f.toRingHom = fibreBoundaryIncidenceAt θ (f ∘ y) (f ∘ z) d := by
  have mapEq (a b : Fin 5 → R) :
      f.comp (aeval (R := ℂ) (Sum.elim a b)) = aeval (R := ℂ) (Sum.elim (f ∘ a) (f ∘ b)) := by
    apply algHom_ext
    rintro (i|i) <;> simp
  unfold fibreBoundaryIncidenceAt
  rw [Ideal.map_map]
  by_cases hd : d=2
  · simp only [ite_eq_left hd]
    change (ambientIdeal θ (Function.Embedding.refl _)).map (f.comp (aeval (Sum.elim y z))).toRingHom=_
    rw [mapEq]
  · simp only [ite_eq_right hd]
    change (ambientIdeal θ (Function.Embedding.refl _)).map (f.comp (aeval (Sum.elim z y))).toRingHom=_
    rw [mapEq]

private theorem oppositeTranscendental {K : Type} [Field K] [Algebra ℂ K]
    (x z : Fin 5 → K) (z0 : z 0=1) (gen : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range z)=⊤)
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) :
    ∃ i : Fin 4, Transcendental (blockField x) (z i.succ) := by
  let F := blockField x
  let U := algebraicClosure F K
  by_contra! allAlg
  have contain : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range z)≤U.restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact U.algebraMap_mem (⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩:F)
    · cases i using Fin.cases with
      | zero => rw [z0]; exact U.one_mem
      | succ i => exact mem_algebraicClosure_iff.mpr (not_not.mp (allAlg i))
  rw [gen] at contain
  have alg : Algebra.IsAlgebraic F K := ⟨fun a => mem_algebraicClosure_iff.mp (contain (show a∈⊤ from trivial))⟩
  have : FaithfulSMul ℂ F := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap ℂ F).injective
  have : FaithfulSMul F K := (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F K).injective
  have tower := trdeg_add_eq ℂ F (A := K)
  rw [trdeg_eq_zero_iff.mpr alg,add_zero] at tower
  exact dim.ne tower

/-- On the double zeroth chart over the function field of either base
surface, the original three-equation ideal is exactly the kernel of the
given branch. In particular the generic fibre is reduced. -/
theorem fibreBoundaryBranchGenericFibre {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x z : Fin 5 → K) (d h : ℕ)
    (side : (x=D.a ∧ z=D.b ∧ d=2 ∧ h=1) ∨ (x=D.b ∧ z=D.a ∧ d=1 ∧ h=2))
    (dim : Algebra.trdeg ℂ (blockField x)<Algebra.trdeg ℂ K) :
    let F := blockField x
    let y (i : Fin 5) : F := ⟨_,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    let v : Fin 5 → MvPolynomial (Fin 4) F := Fin.cons 1 X
    fibreBoundaryIncidenceAt D.θ (C ∘ y) v d=RingHom.ker (aeval (R := F) (z ∘ Fin.succ)).toRingHom := by
  intro F y v
  have orient : (d=2 ∧ h=1) ∨ (d=1 ∧ h=2) := side.imp (fun a => a.2.2) (fun a => a.2.2)
  have norm : y 0=1 ∧ z 0=1 := by
    rcases side with ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_⟩
    · exact ⟨Subtype.ext D.normalized.1,D.normalized.2⟩
    · exact ⟨Subtype.ext D.normalized.2,D.normalized.1⟩
  have unit (i) : y i≠0 := by
    intro eqn
    have zero : x i=0 := congrArg Subtype.val eqn
    rcases side with ⟨rfl,_,_,_⟩ | ⟨rfl,_,_,_⟩
    · exact (D.unitCoords i).1 zero
    · exact (D.unitCoords i).2 zero
  let ev := aeval (R := F) (z ∘ Fin.succ)
  have gen : IntermediateField.adjoin ℂ (Set.range x ∪ Set.range z)=⊤ := by
    rcases side with ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_,_⟩
    · exact D.generated
    · rw [Set.union_comm]; exact D.generated
  let k := algebraMap ℂ K
  let den := D.n-k (D.θ 0)
  have rel (i) : den*(x i^d*z i^h)=D.n-k (D.θ i) := by
    rcases side with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> simpa [den,k,mul_assoc,mul_left_comm,mul_comm] using D.incidence i
  have nz : den≠0 := by
    intro hz
    have v1 := rel 1
    rw [hz,zero_mul] at v1
    exact D.distinct.ne (by decide : (0:Fin 5)≠1) (k.injective ((sub_eq_zero.mp hz).symm.trans (sub_eq_zero.mp v1.symm)))
  have inc : fibreBoundaryIncidenceAt D.θ x z d=⊥ := by
    apply (fibreBoundaryIncidencePencil D.θ D.distinct x z d h orient).mpr
    refine ⟨D.n/den,-den⁻¹,fun i => ?_⟩
    change x i^d*z i^h=D.n/den+k (D.θ i)*(-den⁻¹)
    field_simp [nz]
    linear_combination rel i
  have lc : ev.restrictScalars ℂ ∘ (C ∘ y)=x := funext fun i => by exact ev.commutes (y i)
  have rc : ev.restrictScalars ℂ ∘ v=z := by
    funext i
    cases i using Fin.cases with
    | zero => simp [v,norm.2]
    | succ i => simp [v,ev]
  have mapped := fibreBoundaryIncidenceAtMap (ev.restrictScalars ℂ) D.θ (C ∘ y) v d
  rw [lc,rc,inc] at mapped
  have inside := Ideal.map_le_iff_le_comap.mp mapped.le
  have chart := fibreBoundaryGenericFibreChart D.θ D.distinct y norm.1 unit d h orient
  change fibreBoundaryIncidenceAt D.θ (C ∘ y) v d=_ at chart
  rw [chart] at inside ⊢
  apply fibreBoundaryGenericFibreKernel _ ((algebraMap ℂ F).injective.comp D.distinct) _ (fun i => pow_ne_zero _ (unit _)) h
    (orient.imp And.right And.right) _ (oppositeTranscendental x z norm.2 gen dim) inside

end
end SquareFreeQuintic
