/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchReindex
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneUnitBranch
import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling

/-! The bounded chart and its particular projection degree persist when the
coefficient embeddings are reordered and the two generic pivots are changed. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem coneKerScale {h : ℕ} (a b : Fin h → K) (u v : K) :
    RingHom.ker (coneScaleEval a b) ≤ RingHom.ker (coneScaleEval (fun i => u*a i) (fun i => v*b i)) := by
  let scale := eval₂Hom C (fun t : Bool => C (if t then v else u)*X t)
  have eqn : scale.comp (coneScaleEval a b)=coneScaleEval (fun i => u*a i) (fun i => v*b i) := by
    apply ringHom_ext
    · intro c; simp [scale,coneScaleEval]
    · intro j
      cases j <;> simp [scale,coneScaleEval,mul_comm,mul_left_comm]
  intro P zero
  change coneScaleEval a b P=0 at zero
  change coneScaleEval _ _ P=0
  rw [←eqn,RingHom.comp_apply,zero,map_zero]

/-- Keep the order of the selected coordinates while relabeling its five
ambient axes. Neither the image ideal nor the two ratio fields change. -/
theorem reindexedBranchProjection (D : Branch K) (π : Equiv.Perm (Fin 5)) {h : ℕ} (I : Fin h ↪ Fin 5) :
    let J := I.trans π.symm.toEmbedding
    imageIdeal (reindexedBranch D π) J=imageIdeal D I ∧
      ambientIdeal (reindexedBranch D π).θ J=ambientIdeal D.θ I ∧
      pairedField (reindexedBranch D π) J=pairedField D I := by
  intro J
  let a := D.a ∘ I
  let b := D.b ∘ I
  let u := D.a (π 0)
  let v := D.b (π 0)
  have A : (reindexedBranch D π).a ∘ J=fun i => u⁻¹*a i := by
    funext i; simp [a,u,J,reindexedBranch,div_eq_inv_mul,mul_comm]
  have B : (reindexedBranch D π).b ∘ J=fun i => v⁻¹*b i := by
    funext i; simp [b,v,J,reindexedBranch,div_eq_inv_mul,mul_comm]
  have un : u≠0 := (D.unitCoords _).1
  have vn : v≠0 := (D.unitCoords _).2
  refine ⟨?_,?_,?_⟩
  · change RingHom.ker (coneScaleEval ((reindexedBranch D π).a ∘ J) ((reindexedBranch D π).b ∘ J))=RingHom.ker (coneScaleEval a b)
    rw [A,B]
    refine le_antisymm ?_ (coneKerScale a b _ _)
    simpa only [←mul_assoc,mul_inv_cancel₀ un,mul_inv_cancel₀ vn,one_mul] using
      coneKerScale (fun i => u⁻¹*a i) (fun i => v⁻¹*b i) u v
  · simp only [ambientIdeal,reindexedBranch,J,Function.comp_apply,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply]
  · simp only [pairedField,reindexedBranch,J,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply,
      div_div_div_cancel_right₀ (D.unitCoords (π 0)).1,div_div_div_cancel_right₀ (D.unitCoords (π 0)).2]

/-- The same bounded five-line chart, homogeneous time pencil, and exact
orders at its five roots represent the reordered branch in any embedding. -/
def reindexedPlanePencil (D : Branch K) (π : Equiv.Perm (Fin 5)) (m : PlaneBranchPencilModel D) :
    PlaneBranchPencilModel (reindexedBranch D π) := by
  let J := m.idx.trans π.symm.toEmbedding
  let A := m.chart.submatrix π id
  let u := D.a (π 0)
  have un : u≠0 := (D.unitCoords _).1
  have x : (reindexedBranch D π).a ∘ J=u⁻¹ • (D.a ∘ m.idx) := by
    funext i; simp [u,J,reindexedBranch,Pi.smul_apply,div_eq_inv_mul,mul_comm]
  have scale {Q : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hom : Q.IsHomogeneous d) :
      aeval ((reindexedBranch D π).a ∘ J) Q=u⁻¹^d*aeval (D.a ∘ m.idx) Q := by
    rw [x,hom.aeval_smul_of_algebra,smul_eq_mul]
  have sec := reindexedBranchProjection D π m.idx
  refine ⟨J,A,?_,fun i => m.bounded (π i),?_,fun i => m.prime (π i),
    fun _ _ h => m.separate (π.injective.ne h),?_,m.l,m.P,?_,m.g,m.N,m.L,m.positive,m.numeratorDegree,
    m.denominatorDegree,m.primitive,?_,?_,m.v,m.Q ∘ π,fun i => m.root (π i),fun i => m.exactOrder (π i)⟩
  · simpa [A,J,Matrix.submatrix_submatrix,Function.comp_def] using m.identity
  · intro i
    have linear : (planeCoordinateForm A i).IsHomogeneous 1  := by
      apply IsHomogeneous.sum
      exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
    rw [scale linear,pow_one]
    change _*aeval _ (planeCoordinateForm m.chart (π i))=_
    rw [m.coordinates]
    exact (div_eq_inv_mul ..).symm
  · intro x live
    obtain ⟨i,j,lt,other⟩ := m.position x live
    have keep (t) (hi : t≠π.symm i) (hj : t≠π.symm j) : eval x (planeCoordinateForm A t)≠0 :=
      other (π t) (fun h => hi (π.eq_symm_apply.mpr h)) (fun h => hj (π.eq_symm_apply.mpr h))
    rcases lt_or_gt_of_ne (π.symm.injective.ne lt.ne) with less|more
    · exact ⟨_,_,less,keep⟩
    · exact ⟨_,_,more,fun t hj hi => keep t hi hj⟩
  · change sectionEquation _ _ _ _ _ ∧ pairedField _ _=⊤
    simp only [sectionEquation,J,sec.1,sec.2.1,sec.2.2]
    exact m.sectionEq
  · rw [scale m.denominatorDegree]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero un)) m.denominator
  · rw [scale m.numeratorDegree,scale m.denominatorDegree,m.time]
    change _=D.n*_
    ring

end
end SquareFreeQuintic
