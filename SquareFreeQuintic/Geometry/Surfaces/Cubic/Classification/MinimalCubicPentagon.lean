/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicSurface
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! A rank-three quadric in the scroll and cone models excludes a coordinate pentagon. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "PlaneMap" => Matrix (Fin 3) (Fin 5) ℂ

/-- In either standard model, three independent linear forms on the original
coordinates satisfy the equation of the smooth plane conic. -/
theorem minimalCubicConicProjection {K : Type*} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (chart : minimalCubicChart x) :
    ∃ A : PlaneMap,LinearIndependent ℂ A.row ∧
      let v := (A.map (algebraMap ℂ K)).mulVec x
      v 0*v 2=v 1^2 := by
  obtain ⟨M,det,t,u,z,_,model⟩ := chart
  have rows (r : Fin 3 → Fin 5) (inj : Function.Injective r) :
      LinearIndependent ℂ (M.submatrix r id).row := (linearIndependent_rows_of_det_ne_zero det).comp r inj
  rcases model with scroll|cone
  · let r : Fin 3 → Fin 5 := ![2,3,4]
    refine ⟨M.submatrix r id,rows r (by decide),?_⟩
    change (∑ j,algebraMap ℂ K (M 2 j)*x j)*(∑ j,algebraMap ℂ K (M 4 j)*x j)=
      (∑ j,algebraMap ℂ K (M 3 j)*x j)^2
    rw [congrFun scroll 2,congrFun scroll 4,congrFun scroll 3]
    dsimp
    ring
  · let r : Fin 3 → Fin 5 := ![0,1,2]
    refine ⟨M.submatrix r id,rows r (by decide),?_⟩
    change (∑ j,algebraMap ℂ K (M 0 j)*x j)*(∑ j,algebraMap ℂ K (M 2 j)*x j)=
      (∑ j,algebraMap ℂ K (M 1 j)*x j)^2
    rw [congrFun cone 0,congrFun cone 2,congrFun cone 1]
    dsimp
    ring

private def polar (a b : Fin 3 → ℂ) : ℂ := a 0*b 2+a 2*b 0-2*a 1*b 1

set_option maxRecDepth 12000 in
private theorem pentagonTriple : ∀ f : Fin 3 → Fin 5,Function.Injective f →
    ∃ p q : Fin 3,p≠q ∧ f q=f p+1 := by decide

private theorem conicPentagon (A : PlaneMap) (ind : LinearIndependent ℂ A.row)
    (σ : Equiv.Perm (Fin 5))
    (vertices : ∀ i,polar (A.col (σ i)) (A.col (σ i))=0)
    (edges : ∀ i,polar (A.col (σ i)) (A.col (σ (i+1)))=0) : False := by
  obtain ⟨e,nonzero⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp ind
  let U := A.submatrix id e
  let H : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1; 0,-2,0; 1,0,0]
  let B := U.transpose*H*U
  have hn : H.det≠0 := by norm_num [H,det_fin_three]
  have nz : B.det≠0 := by
    rw [show B=U.transpose*H*U from rfl,det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero nonzero hn) nonzero
  have entry (i j : Fin 3) : B i j=polar (A.col (e i)) (A.col (e j)) := by
    simp [B,U,H,Matrix.mul_apply,Fin.sum_univ_three,polar]
    ring
  have diag (i : Fin 3) : B i i=0 := by simpa only [entry,Equiv.apply_symm_apply] using vertices (σ.symm (e i))
  have symm (i j : Fin 3) : B j i=B i j := by rw [entry,entry]; unfold polar; ring
  obtain ⟨p,q,ne,adj⟩ := pentagonTriple (σ.symm ∘ e) (σ.symm.injective.comp e.injective)
  have eqn : σ (σ.symm (e p)+1)=e q := by simpa [Function.comp_def] using congrArg σ adj.symm
  have edge : B p q=0 := by simpa only [entry,Equiv.apply_symm_apply,eqn] using edges (σ.symm (e p))
  have back : B q p=0 := (symm p q).trans edge
  have off : (B 0 1=0 ∧ B 1 0=0) ∨ (B 0 2=0 ∧ B 2 0=0) ∨ (B 1 2=0 ∧ B 2 1=0) := by
    fin_cases p <;> fin_cases q <;> first
      | exact (ne rfl).elim
      | exact Or.inl ⟨edge,back⟩
      | exact Or.inl ⟨back,edge⟩
      | exact Or.inr (Or.inl ⟨edge,back⟩)
      | exact Or.inr (Or.inl ⟨back,edge⟩)
      | exact Or.inr (Or.inr ⟨edge,back⟩)
      | exact Or.inr (Or.inr ⟨back,edge⟩)
  apply nz
  rcases off with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> simp [det_fin_three,diag,h,h']


/-- No cyclic ordering of the five coordinate points has all five of
its coordinate lines on a nondegenerate integral cubic surface. -/
theorem minimalCubicNoCoordinatePentagon {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (ind : LinearIndependent ℂ x) (deg : projectedDegree x 2 3)
    (σ : Equiv.Perm (Fin 5)) :
    ¬∀ (i : Fin 5) (s t : ℂ),
      fibreCentreOnProjectedSurface x (Pi.single (σ i) s + Pi.single (σ (i+1)) t) := by
  intro pentagon
  obtain ⟨A,rows,hA⟩ := minimalCubicConicProjection x (minimalCubicSurface x one ind deg)
  let L (j : Fin 3) : A₅ := ∑ k,C (A j k)*X k
  let Q := L 0*L 2-L 1^2
  have linear (j) : (L j).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun k _ => (isHomogeneous_X ..).C_mul (A j k)
  have hom : Q.IsHomogeneous 2 := ((linear 0).mul (linear 2)).sub ((linear 1).pow 2)
  have vanish : aeval x Q=0 := by
    simpa only [Q,L,map_sub,map_pow,map_mul,map_sum,aeval_C,aeval_X,sub_eq_zero,
      Matrix.mulVec,Matrix.map_apply,dotProduct] using hA
  have evalL (j : Fin 3) (z : Fin 5 → ℂ) : aeval z (L j)=A.mulVec z j := by
    simp [L,Matrix.mulVec,dotProduct]
  have line (i : Fin 5) (s t : ℂ) :
      let v := A.mulVec (Pi.single (σ i) s + Pi.single (σ (i+1)) t)
      v 0*v 2=v 1^2 := by
    simpa only [Q,map_sub,map_mul,map_pow,evalL,sub_eq_zero] using pentagon i s t Q 2 hom vanish
  have vertex (i : Fin 5) : A 0 (σ i)*A 2 (σ i)=A 1 (σ i)^2 := by
    simpa [Matrix.mulVec_add,Matrix.mulVec_single] using line i 1 0
  apply conicPentagon A rows σ
  · intro i
    dsimp [polar]
    linear_combination 2*vertex i
  · intro i
    have both := line i 1 1
    simp [Matrix.mulVec_add,Matrix.mulVec_single] at both
    dsimp [polar]
    linear_combination both-vertex i-vertex (i+1)

end
end SquareFreeQuintic
