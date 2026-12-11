/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicGraph
public import TauCeti.LinearAlgebra.Matrix.Rank

/-! Projecting the plane of the conic to three of the integral coordinate axes. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Matrix Finset
noncomputable section

/-- The three homogeneous coordinates of the quadratic Veronese in increasing
order of the exponent of the first parameter. -/
def curveConicVeronese {k : Type*} [CommSemiring k] (z : Fin 2 → k) (i : Fin 3) : k :=
  z 0^i.val*z 1^(2-i.val)

/-- In any invertible coordinate system, some three ordinary coordinate axes
identify the conic's plane with projective two-space. The same matrix acts on
each parameter vector, including parameters at infinity. -/
theorem curveConicPlaneAxes (A : Fin 5 → ℂ[X])
    (full : Submodule.span ℂ (Set.range A)=degreeLE ℂ ((2:ℕ):WithBot ℕ))
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    ∃ (axes : Fin 3 ↪ Fin 5) (M : Matrix (Fin 3) (Fin 3) ℂ),M.det≠0 ∧
      ∀ (z : Fin 2 → ℂ) (j : Fin 3),
        U.mulVec (fun k => MvPolynomial.eval z ((A k).homogenize 2)) (axes j)=
          M.mulVec (curveConicVeronese z) j := by
  classical
  obtain ⟨C,V,fromA,toA⟩ := curveConicCoordinateRows A full
  let N : Matrix (Fin 5) (Fin 3) ℂ := fun i j => (A i).coeff j.val
  let B := U*N
  let left := C.submatrix (fun j : Fin 3 => j.castLE (by decide : 3≤5)) id
  have inverse : left*N=1 := by
    ext i j
    have h := congrArg (fun f : ℂ[X] => f.coeff j.val) (fromA i)
    simp only [finsetSum_coeff,coeff_X_pow] at h
    change (∑ a,left i a*N a j)=_
    simpa [left,N,Matrix.one_apply,Fin.ext_iff,eq_comm] using h
  have inj : Function.Injective B.mulVec := by
    intro x y eqn
    have unu := congrArg (fun w => (left*U⁻¹).mulVec w) eqn
    simpa only [B,mulVec_mulVec,Matrix.mul_assoc,←Matrix.mul_assoc U⁻¹ U N,
      Matrix.nonsing_inv_mul U unit,Matrix.one_mul,inverse,one_mulVec] using unu
  have li : LinearIndependent ℂ B.transpose.row := Matrix.mulVec_injective_iff.mp inj
  obtain ⟨axes,nz⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp li
  let M := B.submatrix axes id
  have det : M.det≠0 := fun dead => nz ((det_transpose M).trans dead)
  refine ⟨axes,M,det,fun z j => ?_⟩
  have coeff (i k) : V i k=N i k := by
    have h := congrArg (fun f : ℂ[X] => f.coeff k.val) (toA i)
    simpa [N,finsetSum_coeff,coeff_X_pow,←Fin.ext_iff] using h
  have eval (i) : MvPolynomial.eval z ((A i).homogenize 2)=N.mulVec (curveConicVeronese z) i := by
    rw [←toA i,homogenize_finsetSum,map_sum]
    change (∑ k : Fin 3,_) = ∑ k : Fin 3,N i k*curveConicVeronese z k
    apply sum_congr rfl
    intro k _
    rw [homogenize_smul,homogenize_X_pow (by omega : k.val≤2)]
    simp [curveConicVeronese,coeff,Algebra.smul_def]
  simp_rw [eval]
  exact congrFun (mulVec_mulVec (curveConicVeronese z) U N) (axes j)

end
end SquareFreeQuintic
