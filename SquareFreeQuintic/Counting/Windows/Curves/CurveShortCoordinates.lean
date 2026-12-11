/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveAffineBlock
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeColumns

/-! Active coordinates of a polynomial block in the short basis. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset Module
noncomputable section

/-- Every integral basis, after any axis permutation, has a coordinate attaining
the original degree. Its evaluations use the actual unscaled short coordinates. -/
theorem curveShortCoordinate {d : ℕ} (p : Fin 5 → Polynomial ℤ)
    (bound : ∀ i,(p i).natDegree≤d) (active : ∃ i,(p i).coeff d≠0)
    (e : Fin 5 ≃ Fin 5) (basis : Basis (Fin 5) ℤ (Fin 5 → ℤ)) :
    ∃ i : Fin 5,∃ f : Polynomial ℤ,f.natDegree=d ∧ ∀ (g c t : ℤ) (v : Fin 5 → ℤ),
      (∀ k,g*v k=c*(p k).eval t) → g*basis.repr (v ∘ e) i=c*f.eval t := by
  classical
  let A := shortBasisMatrix basis
  let f (i : Fin 5) : Polynomial ℤ := ∑ j,Polynomial.C (A i j)*p (e j)
  let top (j : Fin 5) := (p (e j)).coeff d
  have id (i) : (f i).coeff d=basis.repr top i := by
    rw [←congrFun (shortBasisMatrixValue basis top) i]
    simp [f,A,top,Matrix.mulVec,dotProduct]
  have nz : ∃ i,(f i).coeff d≠0 := by
    by_contra! zero
    have dead : basis.repr top=0 := Finsupp.ext (fun i => (id i).symm.trans (zero i))
    have van := basis.repr.map_eq_zero_iff.mp dead
    obtain ⟨j,live⟩ := active
    exact live (by simpa [top] using congrFun van (e.symm j))
  obtain ⟨i,hi⟩ := nz
  refine ⟨i,f i,(natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_C_mul_le ..).trans (bound (e j)))).antisymm (le_natDegree_of_ne_zero hi),?_⟩
  intro g c t v rows
  rw [←congrFun (shortBasisMatrixValue basis (v ∘ e)) i]
  simp only [f,Matrix.mulVec,dotProduct,Function.comp_apply,eval_finsetSum,eval_mul,eval_C,mul_sum]
  apply sum_congr rfl
  intro j _
  linear_combination A i j * rows (e j)

end
end SquareFreeQuintic
