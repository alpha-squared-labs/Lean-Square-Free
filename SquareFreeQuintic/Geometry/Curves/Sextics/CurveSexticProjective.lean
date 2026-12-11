/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurvePoleDescent
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveAffineBlock

/-! The two original embedding blocks in a rational projective parameter. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
variable {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]

/-- The parameter axes are original integral basis coordinates. The two
homogeneous blocks are in conjugate coordinates, both at the generic point
and at every complex projective point of the original curve. -/
structure CurveSexticProjectiveChart (T : IntegralEmbeddingChart L 5) (D : Branch K)
    extends CurveParameterForms 1 4 where
  i : Fin 5
  j : Fin 5
  equiv : RatFunc ℂ ≃ₐ[ℂ] K
  parameter : equiv RatFunc.X=(T.A⁻¹.map (algebraMap ℂ K)).mulVec D.a i /
    (T.A⁻¹.map (algebraMap ℂ K)).mulVec D.a j
  axes : ∀ v : Fin 2 → ℂ,
    let raw := T.A⁻¹.mulVec (fun k => eval v (left k))
    raw i=v 0 ∧ raw j=v 1
  generic : let z := (T.A⁻¹.map (algebraMap ℂ K)).mulVec D.a
    ∃ u : K,u≠0 ∧ ∀ k,aeval ![z i,z j] (left k)=D.a k ∧ aeval ![z i,z j] (right k)=u*D.b k
  points : ∀ x y : Fin 5 → ℂ,onBranch D x y →
    let w := T.A⁻¹.mulVec x
    (w i≠0 ∨ w j≠0) ∧ (∀ k,eval ![w i,w j] (left k)=x k) ∧
    ∃ r : ℂ,r≠0 ∧ ∀ k,y k=r*eval ![w i,w j] (right k)

/-- Both polynomial blocks may be chosen on a single projective line, before
fixing a point or a prime window. -/
theorem curveSexticProjectiveChart (T : IntegralEmbeddingChart L 5) (D : Branch K)
    (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) (linear : d 0=1) (quartic : d 1=4) :
    Nonempty (CurveSexticProjectiveChart T D) := by
  classical
  let U := T.A⁻¹
  have unit : IsUnit T.A.det := Ne.isUnit T.det_ne_zero
  have iu : IsUnit U.det := by rw [show U=T.A⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv']; exact unit.inv
  let z := (U.map (algebraMap ℂ K)).mulVec D.a
  obtain ⟨i,j,e,c,b,h,B,param,axes,deg,hom,free,genA,⟨u,nu,genB⟩,points⟩ :=
    curveRationalGraphGeneric D d mixed false linear U 1 iu (by simp)
  have deg4 : h=4 := deg.trans quartic
  clear deg
  subst h
  let row (v : Fin 2 → ℂ) (k : Fin 5) := c k*v 0+b k*v 1
  let a (k : Fin 5) : MvPolynomial (Fin 2) ℂ := C (c k)*X 0+C (b k)*X 1
  let A (k : Fin 5) : MvPolynomial (Fin 2) ℂ := ∑ l,C (T.A k l)*a l
  have affine (v : Fin 2 → ℂ) (k) : eval v (A k)=T.A.mulVec (row v) k := by simp [A,a,row,mulVec,dotProduct]
  have raw (v : Fin 2 → ℂ) : U.mulVec (fun k => eval v (A k))=row v := by
    simp_rw [affine]
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul T.A unit,one_mulVec]
  have piv (v : Fin 2 → ℂ) : (row v i=v 0) ∧ (row v j=v 1) := by simp [row,axes]
  have recover (w : Fin 5 → ℂ) : T.A.mulVec (U.mulVec w)=w := by rw [mulVec_mulVec,Matrix.mul_nonsing_inv T.A unit,one_mulVec]
  have genback : (T.A.map (algebraMap ℂ K)).mulVec z=D.a := by
    change (T.A.map (algebraMap ℂ K)).mulVec ((U.map (algebraMap ℂ K)).mulVec D.a)=D.a
    rw [mulVec_mulVec,←Matrix.map_mul,Matrix.mul_nonsing_inv T.A unit]; simp
  refine ⟨{ left:=A, right:=B, left_degree:=?_, right_degree:=hom, left_free:=?_, right_free:=free,
            i:=i, j:=j, equiv:=e, parameter:=param, axes:=?_, generic:=?_, points:=?_ }⟩
  · intro k
    apply IsHomogeneous.sum
    intro l _
    exact (((isHomogeneous_X ℂ (0:Fin 2)).C_mul _).add ((isHomogeneous_X ℂ (1:Fin 2)).C_mul _)).C_mul _
  · intro v nv
    by_contra! all
    have dead : row v=0 := (raw v).symm.trans (by rw [show (fun k => eval v (A k))=0 from funext all,mulVec_zero])
    exact nv (funext fun k => by
      fin_cases k
      · exact (piv v).1.symm.trans (congrFun dead i)
      · exact (piv v).2.symm.trans (congrFun dead j))
  · exact fun v => raw v ▸ piv v
  · refine ⟨u,nu,fun k => ⟨?_,?_⟩⟩
    · have lin (l) : aeval ![z i,z j] (a l)=z l := by
        have genA_l := genA l
        change z l=c l • z i+b l • z j at genA_l
        simpa only [a,map_add,map_mul,aeval_C,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.smul_def] using genA_l.symm
      change aeval ![z i,z j] (A k)=D.a k
      simp only [A,map_sum,map_mul,aeval_C,lin]
      exact congrFun genback k
    · simpa using genB k
  · intro x y pt
    obtain ⟨live,line,r,nr,other⟩ := points x y pt
    let w := U.mulVec x
    have roweq : row ![w i,w j]=w := funext fun k => (line k).symm
    refine ⟨live,fun k => (affine _ k).trans ?_,r,nr,?_⟩
    · rw [roweq]; exact congrFun (recover x) k
    · simpa using other

end
end SquareFreeQuintic
