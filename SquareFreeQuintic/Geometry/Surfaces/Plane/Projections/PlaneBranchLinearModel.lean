/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneBranchRank
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencilPoints
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticCenter
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem generalPosition (A : Matrix (Fin 5) (Fin 3) ℂ)
    (units : ∀ J : Fin 3 ↪ Fin 5, IsUnit (A.submatrix J id)) :
    (Pairwise fun i j => ¬planeCoordinateForm A i ∣ planeCoordinateForm A j) ∧
    ∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧ ∀ t,t≠i → t≠j → eval x (planeCoordinateForm A t)≠0 := by
  classical
  let form := planeCoordinateForm A
  have val (x : Fin 3 → ℂ) (i) : eval x (form i) = A.mulVec x i := by
    simp [form,planeCoordinateForm,Matrix.mulVec,dotProduct]
  have triple {i j k : Fin 5} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      Function.Injective (![i,j,k] : Fin 3 → Fin 5) := by
    intro a b eqn
    fin_cases a <;> fin_cases b <;> simp_all
  constructor
  · intro i j neq div
    obtain ⟨k,ik,jk⟩ := (by decide : ∀ i j : Fin 5, ∃ k, i≠k ∧ j≠k) i j
    let J : Fin 3 ↪ Fin 5 := ⟨![i,j,k],triple neq ik jk⟩
    obtain ⟨x,px⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (units J) (![0,1,0] : Fin 3 → ℂ)
    have a0 : eval x (form i)=0 := (val x i).trans (congrFun px 0)
    have a1 : eval x (form j)=1 := (val x j).trans (congrFun px 1)
    obtain ⟨q,hq⟩ := div
    change form j = form i*q at hq
    rw [hq,map_mul,a0,zero_mul] at a1
    exact zero_ne_one a1
  · intro x nz
    let Z := univ.filter fun i => eval x (form i)=0
    have small : Z.card ≤ 2 := by
      by_contra! large
      obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp large
      let J : Fin 3 ↪ Fin 5 := ⟨![i,j,k],triple ij ik jk⟩
      apply nz
      apply Matrix.mulVec_injective_iff_isUnit.mpr (units J)
      rw [Matrix.mulVec_zero]
      have zero (t) (h : t ∈ Z) : A.mulVec x t=0 := (val x t).symm.trans (mem_filter.mp h).2
      funext t
      fin_cases t
      · exact zero i hi
      · exact zero j hj
      · exact zero k hk
    obtain ⟨T,cover,_,two⟩ := exists_subsuperset_card_eq (subset_univ Z) small (by decide)
    obtain ⟨i,j,ij,eqn⟩ := card_eq_two.mp two
    have good t (ti : t≠i) (tj : t≠j) (z : eval x (form t)=0) : False := by
      have h := cover (mem_filter.mpr ⟨mem_univ t,z⟩)
      simp [eqn,ti,tj] at h
    exact (lt_or_gt_of_ne ij).elim (fun h => ⟨i,j,h,good⟩) (fun h => ⟨j,i,h,fun t a b => good t b a⟩)

/-- A single bounded chart of the original unit-intersection branch realizes
the five generic coordinates. Every three line restrictions are independent. -/
theorem planeBranchFiveLines (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) :
    ∃ I : Fin 3 ↪ Fin 5, ∃ A : Matrix (Fin 5) (Fin 3) ℂ, A.submatrix I id=1 ∧
      (∀ i j, ‖A i j‖≤1) ∧ (∀ i, aeval (D.a ∘ I) (planeCoordinateForm A i) = D.a i) ∧
      (∀ J : Fin 3 ↪ Fin 5, IsUnit (A.submatrix J id)) ∧
      (∀ i, Prime (planeCoordinateForm A i)) ∧
      (Pairwise fun i j => ¬planeCoordinateForm A i ∣ planeCoordinateForm A j) ∧
      ∀ x : Fin 3 → ℂ, x≠0 → ∃ i j : Fin 5, i<j ∧ ∀ t,t≠i → t≠j → eval x (planeCoordinateForm A t)≠0 := by
  classical
  have rank := planeBranchLinearRank D full mixed unit
  obtain ⟨B,s,br,expr⟩ := planeBranchCoordinatePresentation D rank
  obtain ⟨I,A,_,ident,bound,rec,_⟩ := planeUniformCoordinateChart B br
  have product : A * B.submatrix I id = B := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    exact rec v
  let f := Fintype.linearCombination ℂ (D.a ∘ s)
  let h := Fintype.linearCombination ℂ (D.a ∘ I)
  have recover (i) : h (A i) = D.a i := by
    have row : ∑ j,A i j • B (I j) = B i := by
      funext k
      simpa [Matrix.mul_apply] using congrFun (congrFun product i) k
    have pre (t) : f (B t)=D.a t := expr t
    have eqn := congrArg f row
    simpa only [map_sum,map_smul,pre,h,Fintype.linearCombination_apply,Function.comp_apply] using eqn
  have evals (i) : aeval (D.a ∘ I) (planeCoordinateForm A i)=D.a i := by
    simpa [planeCoordinateForm,h,Fintype.linearCombination_apply,Algebra.smul_def] using recover i
  have units (J : Fin 3 ↪ Fin 5) : IsUnit (A.submatrix J id) := by
    let S := univ.map J
    let j (i : Fin 3) : S := ⟨J i,mem_map_of_mem _ (mem_univ i)⟩
    have ind := ((branchCoordinates D D.a (Or.inl rfl) 2 full.2.1).2 S (by simp [S,rank])).comp j
      (fun _ _ e => J.injective (congrArg Subtype.val e))
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    apply LinearIndependent.of_comp h
    change LinearIndependent ℂ (fun i => h (A (J i)))
    simpa only [recover] using (show LinearIndependent ℂ (fun i => D.a (J i)) from ind)
  refine ⟨I,A,ident,bound,evals,units,?_,generalPosition A units⟩
  intro i
  have nz : planeCoordinateForm A i ≠ 0 := fun z => (D.unitCoords i).1 (by rw [←evals,z,map_zero])
  have degree : (planeCoordinateForm A i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun j _ => (isHomogeneous_X ℂ j).C_mul _
  apply (irreducible_of_totalDegree_eq_one (degree.totalDegree nz) ?_).prime
  intro t div
  obtain ⟨m,live⟩ := exists_coeff_ne_zero nz
  exact isUnit_iff_ne_zero.mpr (fun eqn => live (zero_dvd_iff.mp (eqn ▸ div m)))

end
end SquareFreeQuintic
