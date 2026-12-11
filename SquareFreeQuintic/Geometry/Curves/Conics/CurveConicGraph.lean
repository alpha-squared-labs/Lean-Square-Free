/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicSeries
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalGraph
import all SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearImage

/-! Two inverse charts for all projective points of the conic and its graph. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix MvPolynomial
noncomputable section

private theorem fixedRows {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (generic : (M.map (algebraMap ℂ K)).mulVec D.a=D.a)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) : M.mulVec x=x := by
  funext i
  let f := curveRowForm M false i-curveRowForm 1 false i
  have ker : f∈imageIdeal D (Function.Embedding.refl _) := by
    change coneScaleEval D.a D.b f=0
    simp only [f,map_sub,rowAtGeneric,Bool.false_eq_true,ite_false,generic]
    simp
  have zero := pt.2.2 f ker
  apply sub_eq_zero.mp
  simpa [f,map_sub,rowAtPoint] using zero

/-- The primitive blocks on the conic parametrize every actual point of the
original biprojective branch, also over the point at infinity. -/
theorem curveConicGraph {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) (e : RatFunc ℂ ≃ₐ[ℂ] K) (A B : Fin 5 → Polynomial ℂ)
    (left : CurvePrimitiveBlock e D.a 2 A) (right : CurvePrimitiveBlock e D.b (d 1) B)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) :
    ∃ (z : Fin 2 → ℂ) (l r : ℂ),z≠0 ∧ l≠0 ∧ r≠0 ∧
      (∀ i,x i=l*eval z ((A i).homogenize 2)) ∧ (∀ i,y i=r*eval z ((B i).homogenize (d 1))) := by
  classical
  obtain ⟨U,V,basis,back⟩ := curveConicCoordinateRows A (curveConicCompleteSeries D rank d mixed two small e A left)
  let t := e RatFunc.X
  let φ := algebraMap ℂ K
  let g := Polynomial.aeval (R := ℂ) t
  obtain ⟨c,nc,genA⟩ := curvePrimitiveGeneric e _ _ _ left
  obtain ⟨b,nb,genB⟩ := curvePrimitiveGeneric e _ _ _ right
  let z := (U.map φ).mulVec D.a
  let inc (j : Fin 3) := j.castLE (by decide : 3≤5)
  have evalRow {ι : Type} [Fintype ι] (coef : ι → ℂ) (p : ι → Polynomial ℂ) :
      g (∑ i,coef i • p i)=∑ i,φ (coef i)*g (p i) := by
    change g.toLinearMap (∑ i,coef i • p i)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Algebra.smul_def,AlgHom.toLinearMap_apply] using g.toLinearMap.map_smul (coef i) (p i)
  have row (j : Fin 3) : c*z (inc j)=t^j.val := by
    have h := congrArg g (basis j)
    rw [evalRow] at h
    simp only [map_pow,Polynomial.aeval_X,genA,g,t] at h
    change c*(∑ i,φ (U (inc j) i)*D.a i)=_
    simpa only [Finset.mul_sum,mul_left_comm] using h
  let U₃ := U.submatrix inc id
  have undo : ((V*U₃).map φ).mulVec D.a=D.a := by
    rw [Matrix.map_mul,←mulVec_mulVec]
    funext k
    apply mul_left_cancel₀ nc
    have h := congrArg g (back k)
    rw [evalRow] at h
    simp only [map_pow,Polynomial.aeval_X,genA,g,t] at h
    change c*(∑ j : Fin 3,φ (V k j)*z (inc j))=c*D.a k
    rw [Finset.mul_sum]
    simp_rw [show ∀ j : Fin 3,c*(φ (V k j)*z (inc j))=φ (V k j)*t^j.val from fun j => by rw [mul_left_comm,row]]
    exact h
  let w := U.mulVec x
  have live : ¬(w 0=0 ∧ w 1=0 ∧ w 2=0) := by
    rintro ⟨h₀,h₁,h₂⟩
    have dead : U₃.mulVec x=0 := by
      funext j
      change w (inc j)=0
      fin_cases j <;> assumption
    have h := fixedRows D _ undo x y pt
    rw [←mulVec_mulVec,dead,mulVec_zero] at h
    exact pt.1 h.symm
  have tc : t≠0 := (map_ne_zero e).mpr RatFunc.X_ne_zero
  have chooseChart : ∃ i j : Fin 5,(![w i,w j] : Fin 2 → ℂ)≠0 ∧ z j≠0 ∧ z i/z j=t := by
    have chart (i j : Fin 5) (u : K) (nu : u≠0)
        (hi : c*z i=t*u) (hj : c*z j=u) : z j≠0 ∧ z i/z j=t := by
      have nz : z j≠0 := fun dead => nu (by rw [←hj,dead,mul_zero])
      refine ⟨nz,(div_eq_iff nz).mpr (mul_left_cancel₀ nc ?_)⟩
      rw [mul_left_comm,hi,hj]
    by_cases pair : (![w 1,w 0] : Fin 2 → ℂ)≠0
    · exact ⟨1,0,pair,chart 1 0 1 one_ne_zero (by simpa [inc] using row 1) (by simpa [inc] using row 0)⟩
    · have zero := not_ne_iff.mp pair
      have next : (![w 2,w 1] : Fin 2 → ℂ)≠0 := fun dead => live ⟨congrFun zero 1,congrFun zero 0,congrFun dead 0⟩
      exact ⟨2,1,next,chart 2 1 t tc (by simpa [inc,pow_two] using row 2) (by simpa [inc] using row 1)⟩
  obtain ⟨i,j,pair,nj,ratio⟩ := chooseChart
  have gen (v : Fin 5 → K) (p : Fin 5 → Polynomial ℂ) (h : ℕ) (s : K)
      (rep : ∀ k,g (p k)=s*v k) (bound : ∀ k,(p k).natDegree≤h) (k) :
      aeval (![z i,z j] : Fin 2 → K) ((p k).homogenize h)=(s*z j^h)*v k := by
    rw [Polynomial.aeval_homogenize (bound k) _ nj]
    change Polynomial.aeval (z i/z j) (p k)*z j^h=_
    rw [ratio,show Polynomial.aeval t (p k)=s*v k from rep k]; ring
  have block (side : Bool) (p : Fin 5 → Polynomial ℂ) (h : ℕ) (s : K)
      (model : CurvePrimitiveBlock e (if side then D.b else D.a) h p)
      (rep : ∀ k,g (p k)=s*(if side then D.b else D.a) k) :
      ∃ l : ℂ,l≠0 ∧ ∀ k,(if side then y else x) k=l*eval ![w i,w j] ((p k).homogenize h) := by
    have live : (if side then y else x)≠0 := by cases side <;> first | exact pt.1 | exact pt.2.1
    have rep' := curvePencilSpecialization D false side U 1 i j h _ model.2.2.2.1 model.2.2.2.2 (s*z j^h)
      (by simpa using gen _ p h s rep model.2.1) x y pt pair (by simpa using live)
    simpa [w] using rep'
  obtain ⟨l,nl,hl⟩ := block false A 2 c left genA
  obtain ⟨r,nr,hr⟩ := block true B _ b right genB
  exact ⟨_,l,r,pair,nl,nr,hl,hr⟩

end
end SquareFreeQuintic
