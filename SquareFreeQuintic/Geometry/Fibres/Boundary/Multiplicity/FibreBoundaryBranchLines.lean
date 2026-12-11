/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryLineDescent
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryCoordinateLineSum
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchVertices
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchVertices

/-! On the two actual projections of a branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
open Fin.NatCast
noncomputable section

private theorem sixLineHyperplane {K : Type} [Field K] [Algebra ℂ K]
    (v : Fin 5 → K) (nz : ∀ i, v i ≠ 0) (e : ℕ) (surface : projectedDegree v 2 e)
    (c : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0) (scale : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0)
    (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ) (a : Fin 5)
    (actual : ∀ i j, fibreBoundaryLineWeight (fun t => v t / ∑ k, algebraMap ℂ K (c k)*v k)
      c (ρ i) (ρ (i+((j.val+1:ℕ):Fin 5))) (m i j)) :
    ∑ j : Fin 2, ∑ i ∈ univ.filter (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1:ℕ):Fin 5) ≠ a), m i j ≤ e := by
  classical
  let endpt (i : Fin 5) (j : Fin 2) := i+((j.val+1:ℕ):Fin 5)
  let mask := univ.filter (fun p : Fin 2 × Fin 5 => p.2 ≠ a ∧ endpt p.2 p.1 ≠ a)
  let u (p : mask) := ρ p.val.2
  let w (p : mask) := ρ (endpt p.val.2 p.val.1)
  have ne : ∀ i j, i ≠ endpt i j := by decide
  have unique : Function.Injective (fun p : Fin 2 × Fin 5 => ({p.2,endpt p.2 p.1} : Finset (Fin 5))) := by decide
  have apart (p : mask) : u p ≠ w p := ρ.injective.ne (ne _ _)
  have off (p : mask) : ρ a ≠ u p ∧ ρ a ≠ w p := by
    obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp p.property).2
    exact ⟨ρ.injective.ne hi.symm,ρ.injective.ne hj.symm⟩
  have inject : Function.Injective (fun p : mask => ({u p,w p} : Finset (Fin 5))) := by
    intro p q h
    apply Subtype.ext
    apply unique
    simpa only [u,w,Finset.image_insert,Finset.image_singleton,Equiv.symm_apply_apply] using congrArg (Finset.image ρ.symm) h
  have sum := fibreBoundaryCoordinateLineSum v e surface c units scale (ρ a) (nz _) u w apart off inject
    (fun p => m p.val.2 p.val.1) (fun p => actual _ _)
  have counted : (∑ p ∈ mask, m p.2 p.1) ≤ e := (Finset.sum_attach mask (fun p => m p.2 p.1)) ▸ sum
  simpa only [mask,Finset.sum_filter,Fintype.sum_prod_type,endpt] using counted

/-- The five vertices and ten coordinate lines of either
projection carry multiplicities bounded in terms of the
surface degree. Each line orbit contributes three lines to
each coordinate hyperplane. Missing strata have weight zero. -/
theorem fibreBoundaryBranchMultiplicityBounds {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (v : Fin 5 → K) (side : v = D.a ∨ v = D.b) (e : ℕ) (surface : projectedDegree v 2 e) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (vertex : ℕ) (m : Fin 5 → Fin 2 → ℕ),
      let s := ∑ i, algebraMap ℂ K (c i)*v i
      let z (i : Fin 5) := v i/s
      let lines := ∑ j : Fin 2, ∑ i : Fin 5, m i j
      (∀ i, c i ≠ 0) ∧ s ≠ 0 ∧ (∀ i, fibreBoundaryVertexWeight z c i vertex) ∧
      (∀ i j, fibreBoundaryLineWeight z c (ρ i) (ρ (i+((j.val+1:ℕ):Fin 5))) (m i j)) ∧
      (∀ i j, m (i+1) j = m i j) ∧
      (∀ a : Fin 5, ∑ j : Fin 2, ∑ i ∈ univ.filter (fun i : Fin 5 => i ≠ a ∧ i+((j.val+1:ℕ):Fin 5) ≠ a), m i j ≤ e) ∧
      vertex ≤ e/2 ∧ 3*lines ≤ 5*e ∧ lines ≤ 5*(e/3) := by
  classical
  have nz (i : Fin 5) : v i ≠ 0 := side.elim (fun h => h ▸ (D.unitCoords i).1) (fun h => h ▸ (D.unitCoords i).2)
  obtain ⟨c,units,scale,stable⟩ := fibreBoundaryCycleWeights D.θ D.distinct v (fun h => nz 0 (congrFun h 0))
  let z (i : Fin 5) := v i / ∑ t, algebraMap ℂ K (c t)*v t
  obtain ⟨vertex,vbound,vert⟩ := vertexBoundAtWeights D v side nz e surface c units scale stable
  obtain ⟨ρ,σ,τ,π,shift,coeff,_,act⟩ := branchFiveCycle D
  have wc := stable σ π (fun i => (act i).1)
  have projective (j) : τ (v j) = v (π j) / v (π 0) := side.elim (fun h => h ▸ (act j).2.1) (fun h => h ▸ (act j).2.2)
  have zm : ∀ i, τ (z i) = z (π i) := fibreBoundaryCycleCoordinates v nz c σ τ π coeff wc projective
  let endpt (i : Fin 5) (j : Fin 2) := i+((j.val+1:ℕ):Fin 5)
  have unique (i : Fin 5) (j : Fin 2) := fibreBoundaryLineWeightUnique v e surface c scale (ρ i) (ρ (endpt i j)) (units _)
  choose m weight using fun i j => (unique i j).exists
  have cyclic (i : Fin 5) (j : Fin 2) : m (i+1) j = m i j := by
    have next := fibreBoundaryLineWeightTransport z c σ τ π coeff wc zm (ρ i) (ρ (endpt i j)) (m i j) (weight i j)
    rw [shift,shift,show endpt i j+1 = endpt (i+1) j from add_right_comm ..] at next
    exact (unique (i+1) j).unique (weight _ _) next
  have cut (a : Fin 5) := sixLineHyperplane v nz e surface c units scale ρ m a weight
  have bound := fibreBoundaryMultiplicityBounds e vertex m cyclic (by omega) cut
  exact ⟨ρ,c,vertex,m,units,scale,vert,weight,cyclic,cut,bound⟩

end
end SquareFreeQuintic
