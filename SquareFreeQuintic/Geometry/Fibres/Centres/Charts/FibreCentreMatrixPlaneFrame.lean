/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreFramedSourceNorm
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Construct the actual affine frame by inverting the five rows of linear coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem rowRestore {M : Type} [AddCommMonoid M] [Module ℂ M]
    (F : Matrix (Fin 5) (Fin 5) ℂ) (inv : IsUnit F.det) (Y : Fin 5 → M) (k : Fin 5) :
    (∑ j,F⁻¹ k j • (∑ t,F j t • Y t))=Y k := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,←Matrix.mul_apply,Matrix.nonsing_inv_mul F inv]
  simp [Matrix.one_apply]

/-- The first row of the matrix is the chart coordinate, the next two
are the cutting equations, and the last two are the free affine coordinates.
The resulting plane frame has its actual base point and directions given
by the corresponding columns of the inverse. -/
theorem fibreCentreMatrixPlaneFrame (i : Fin 5) (F : Matrix (Fin 5) (Fin 5) ℂ)
    (pivot : F 0=Pi.single i 1) (inv : IsUnit F.det) :
    ∃ B : FibreCentreAffinePlaneFrame i (fibreCentreLinearEquation (F 1)) (fibreCentreLinearEquation (F 2)),
      fibreCentreFrameBasis B=![fun j => F⁻¹ j 0,fun j => -F⁻¹ j 3,fun j => -F⁻¹ j 4] := by
  classical
  let Y : Fin 5 → A₄ := i.insertNth 1 X
  let row (j : Fin 5) := ∑ t,F j t • Y t
  let δ := TauCeti.dehomogenize (R := ℂ) i
  have atRow (j : Fin 5) : δ (fibreCentreLinearEquation (F j))=row j := by
    simp only [row,fibreCentreLinearEquation,map_sum,map_mul,algHom_C,MvPolynomial.algebraMap_eq,TauCeti.dehomogenize_X,δ,Y,smul_eq_C_mul]
  have zeroRow : row 0=1 := by simp [row,pivot,Pi.single_apply,Y]
  let x := fibreCentreLinearEquation (F 1)
  let y := fibreCentreLinearEquation (F 2)
  let π := fibreCentreFrameIntercepts i x y
  let off (j : Fin 5) : A₂ := C (F⁻¹ j 0)+C (F⁻¹ j 1)*X 1+C (F⁻¹ j 2)*X 0
  let v (j : Fin 5) := F⁻¹ j 3
  let w (j : Fin 5) := F⁻¹ j 4
  have offset (j) : π (off j)=C (F⁻¹ j 0)+C (F⁻¹ j 1)*row 1+C (F⁻¹ j 2)*row 2 := by
    simp only [π,off,fibreCentreFrameIntercepts,map_add,map_mul,algHom_C,MvPolynomial.algebraMap_eq,aeval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,x,y,←atRow,δ]
  have expand (j) : Y j=π (off j)+row 3*C (v j)+row 4*C (w j) := by
    have eqn := rowRestore F inv Y j
    change (∑ k,F⁻¹ j k • row k)=Y j at eqn
    rw [←eqn,offset]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.succ_zero_eq_one]
    simp only [smul_eq_C_mul,v,w,zeroRow,mul_one]
    change C (F⁻¹ j 0)+(C (F⁻¹ j 1)*row 1+(C (F⁻¹ j 2)*row 2+(C (F⁻¹ j 3)*row 3+C (F⁻¹ j 4)*row 4)))=_
    ring
  have kr (a b : Fin 5) : (∑ j,F a j*F⁻¹ j b)=if a=b then 1 else 0 := by
    rw [←Matrix.mul_apply,Matrix.mul_nonsing_inv F inv,Matrix.one_apply]
  have atI (b : Fin 5) : F⁻¹ i b=if (0 : Fin 5)=b then 1 else 0 := by
    simpa [pivot,Pi.single_apply] using kr 0 b
  have coord (a b : ℂ) (s : Fin 5) :
      eval (a • v+b • w) (fibreCentreLinearEquation (F s)) =
      a*(if s=3 then 1 else 0)+b*(if s=4 then 1 else 0) := by
    simp only [fibreCentreLinearEquation,map_sum,map_mul,eval_C,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,w]
    simp_rw [mul_add,mul_left_comm (F s _) a,mul_left_comm (F s _) b]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,kr,kr]
  have ind (a b : ℂ) (dead : a • v+b • w=0) : a=0 ∧ b=0 := by
    have l := coord a b 3
    have m := coord a b 4
    rw [dead] at l m
    simpa [fibreCentreLinearEquation] using And.intro l.symm m.symm
  let B : FibreCentreAffinePlaneFrame i x y := {
    free := ![row 3,row 4]
    offset := off
    dir := ![v,w]
    affine := expand
    infinity := by intro k; fin_cases k <;> change F⁻¹ i _=0 <;> rw [atI] <;> norm_num
    independent := ind
    parallel := fun a b => ⟨by simpa [x] using coord a b 1,by simpa [y] using coord a b 2⟩ }
  refine ⟨B,?_⟩
  funext k j
  fin_cases k <;> simp [B,fibreCentreFrameBasis,off,v,w]

end
end SquareFreeQuintic
