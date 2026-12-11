/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryProductPieces

/-! Three incidence shifts on the actual unconstrained product. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial
open scoped Topology
noncomputable section

/-- The actual shifted bihomogeneous coordinate space on the product
of the base with the whole opposite projective four-space. -/
def fibreBoundaryShiftedProduct {R : Type} [CommRing R] [Algebra ℂ R] (x : Fin 5 → R)
    (a b i j : ℕ) : ℝ :=
  if i≤a ∧ j≤b then
    biHilbert (C ∘ x) (fibreBoundaryCoordinateBlock R (Function.Embedding.refl (Fin 5))) (a-i) (b-j)
  else 0

/-- The three-equation Euler difference in the ambient product, on
every positive integral ray in the original order of the two blocks. -/
theorem fibreBoundaryBranchIncidenceEuler {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (e A B : ℕ) (ha : 0<A) (hb : 0<B) :
    (projectedDegree D.a 2 e → Tendsto (fun n : ℕ =>
      6*coneCutDifference (fibreBoundaryShiftedProduct D.a (n*A) (n*B)) [(2,1),(2,1),(2,1)] 0 0/(n:ℝ)^3)
      atTop (𝓝 ((e:ℝ)*(12*(B:ℝ)^3+18*A*B^2+3*A^2*B)))) ∧
    (projectedDegree D.b 2 e → Tendsto (fun n : ℕ =>
      6*coneCutDifference (fibreBoundaryShiftedProduct D.b (n*B) (n*A)) [(1,2),(1,2),(1,2)] 0 0/(n:ℝ)^3)
      atTop (𝓝 ((e:ℝ)*(6*(A:ℝ)^3+36*A^2*B+24*A*B^2)))) := by
  have pieces (x : Fin 5 → K) (a b : ℕ) : fibreBoundaryShiftedProduct x a b =
      fibreBoundaryProductPiece (fun n => (biHilbert x (fun _ => 1) n 0:ℝ)) a b := by
    funext i j
    simp only [fibreBoundaryShiftedProduct,fibreBoundaryProductPiece,
      fibreBoundaryCoordinateProductHilbert,Nat.cast_mul]
  simpa only [pieces] using fibreBoundaryBranchProductLimits D e A B ha hb

end
end SquareFreeQuintic
