/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryVertexBudget

/-! The vertex inequality for either projected base of an actual branch. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

private theorem vertexBoundAtWeights {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (v : Fin 5 → K) (side : v = D.a ∨ v = D.b) (nz : ∀ i, v i ≠ 0)
    (e : ℕ) (surface : projectedDegree v 2 e) (c : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0)
    (scale : ∑ i, algebraMap ℂ K (c i)*v i ≠ 0)
    (stable : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm (Fin 5)), (∀ i, σ (D.θ i) = D.θ (π i)) → ∀ i, σ (c i) = c (π i)) :
    ∃ m : ℕ, m ≤ e/2 ∧ ∀ i, fibreBoundaryVertexWeight (fun j => v j / ∑ l, algebraMap ℂ K (c l)*v l) c i m := by
  let s := ∑ i, algebraMap ℂ K (c i)*v i
  let z (i : Fin 5) := v i/s
  let I := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let A := MvPolynomial (Fin 5) ℂ ⧸ I
  let C (i : Fin 5) := I ≤ RingHom.ker (aeval (R := ℂ) (Pi.single i ((c i)⁻¹))).toRingHom
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have dim : Algebra.trdeg ℂ A ≤ 2 := (normalizedChartData v e surface c scale).2
  have initial : ∃ m : ℕ, fibreBoundaryVertexWeight z c 0 m := by
    by_cases contained : C 0
    · let p := fibreBoundaryCoordinatePoint I 0 ((c 0)⁻¹) contained
      obtain ⟨m,lim⟩ := localSurfaceMultiplicity dim p.asIdeal
      exact ⟨m,fun _ => lim,fun missing => (missing contained).elim⟩
    · exact ⟨0,fun h => (contained h).elim,fun _ => rfl⟩
  obtain ⟨m,atZero⟩ := initial
  have all (i : Fin 5) : fibreBoundaryVertexWeight z c i m := by
    obtain ⟨σ,π,τ,target,coeff,_,act⟩ := branchRootTransport D 0 i
    have weights := stable σ π (fun j => (act j).1)
    have projective (j : Fin 5) : τ (v j) = v (π j) / v (π 0) :=
      side.elim (fun h => h ▸ (act j).2.1) (fun h => h ▸ (act j).2.2)
    rw [←target]
    exact fibreBoundaryVertexTransport z c σ τ π coeff weights
      (fibreBoundaryCycleCoordinates v nz c σ τ π coeff weights projective) 0 m atZero
  refine ⟨m,?_,all⟩
  by_cases every : ∀ i, C i
  · have four := fibreBoundaryFourVertexBound v e surface c scale 0 (nz 0)
      (fun i => inv_ne_zero (units _)) (fun i => every _) (fun _ => m) (fun i => (all _).1 (every _))
    exact four.2 m (fun _ => rfl)
  · obtain ⟨i,off⟩ := not_forall.mp every
    rw [(all i).2 off]
    exact Nat.zero_le _

/-- Vertex part. On either projected surface of an actual branch all
five coordinate vertices have a common intrinsic weight at most
floor(e/2). The affine chart contains all five ambient vertices
and the generic point. Containment in the surface and equality
of multiplicities are both accounted for by the branch descent. -/
theorem fibreBoundaryBranchVertexBound {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (v : Fin 5 → K) (side : v = D.a ∨ v = D.b)
    (e : ℕ) (surface : projectedDegree v 2 e) :
    ∃ (c : Fin 5 → ℂ) (m : ℕ), (∀ i, c i ≠ 0) ∧
      (∑ i, algebraMap ℂ K (c i)*v i ≠ 0) ∧ m ≤ e/2 ∧
      ∀ i, fibreBoundaryVertexWeight (fun j => v j / ∑ l, algebraMap ℂ K (c l)*v l) c i m := by
  have nz (i : Fin 5) : v i ≠ 0 := side.elim (fun h => h ▸ (D.unitCoords i).1) (fun h => h ▸ (D.unitCoords i).2)
  obtain ⟨c,units,scale,stable⟩ := fibreBoundaryCycleWeights D.θ D.distinct v
    (fun zero => nz 0 (congrFun zero 0))
  obtain ⟨m,bound,weight⟩ := vertexBoundAtWeights D v side nz e surface c units scale stable
  exact ⟨c,m,units,scale,bound,weight⟩

end
end SquareFreeQuintic
