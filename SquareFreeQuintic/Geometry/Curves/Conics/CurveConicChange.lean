/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicGraph
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveOriginalGraph
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-! Change of projective parameter and integral coordinate basis on the conic. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix MvPolynomial OAI.QuarticPowerFree
noncomputable section

private theorem changeBlock (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (inv : IsUnit N.det) (h : ℕ)
    (A : Fin 5 → MvPolynomial (Fin 2) ℂ) (hom : ∀ i,(A i).IsHomogeneous h)
    (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,eval z (A i)≠0) :
    ∃ B : Fin 5 → MvPolynomial (Fin 2) ℂ,(∀ i,(B i).IsHomogeneous h) ∧
      (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,eval z (B i)≠0) ∧
      ∀ z : Fin 2 → ℂ,(fun i => eval (N.mulVec z) (B i))=U.mulVec (fun i => eval z (A i)) := by
  let B (i : Fin 5) := ∑ j,C (U i j)*linearSubst N⁻¹ (A j)
  have values (w : Fin 2 → ℂ) : (fun i => eval w (B i))=U.mulVec (fun j => eval (N⁻¹.mulVec w) (A j)) := by
    funext i
    simp [B,eval_linearSubst,mulVec,dotProduct]
  refine ⟨B,fun i => IsHomogeneous.sum _ _ _ fun j _ => ((hom j).linearSubst _).C_mul _,?_,?_⟩
  · intro w live
    by_contra! dead
    have all := (values w).symm.trans (show (fun i => eval w (B i))=0 from funext dead)
    have zero := (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det U).mpr unit)) (all.trans (mulVec_zero U).symm)
    have nz : N⁻¹.mulVec w≠0 := by
      intro kill
      have eqn := congrArg N.mulVec kill
      exact live (by simpa only [mulVec_mulVec,mul_nonsing_inv N inv,one_mulVec,mulVec_zero] using eqn)
    obtain ⟨i,ni⟩ := free _ nz
    exact ni (congrFun zero i)
  · intro z
    simpa only [mulVec_mulVec,nonsing_inv_mul N inv,one_mulVec] using values (N.mulVec z)

/-- In any common parameter frame the two primitive blocks give homogeneous
forms in integral-basis coordinates, covering every point of the original branch. -/
theorem curveConicChangedForms {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (rank : Algebra.trdeg ℂ K=1)
    (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) (two : d 0=2) (small : d 1≤3)
    (e : RatFunc ℂ ≃ₐ[ℂ] K) (A B : Fin 5 → Polynomial ℂ)
    (left : CurvePrimitiveBlock e D.a 2 A) (right : CurvePrimitiveBlock e D.b (d 1) B)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (inv : IsUnit N.det) :
    ∃ F : CurveParameterForms 2 (d 1),curveFormsCover T D F ∧ ∀ z : Fin 2 → ℂ,
      (fun i => eval (N.mulVec z) (F.left i))=T.A⁻¹.mulVec (fun i => eval z ((A i).homogenize 2)) ∧
      (fun i => eval (N.mulVec z) (F.right i))=T.A⁻¹.mulVec (fun i => eval z ((B i).homogenize (d 1))) := by
  have unit : IsUnit T.A⁻¹.det := by rw [det_nonsing_inv,Ring.inverse_eq_inv']; exact T.det_ne_zero.isUnit.inv
  obtain ⟨P,hP,fP,vP⟩ := changeBlock T.A⁻¹ unit N inv _ _ left.2.2.2.1 left.2.2.2.2
  obtain ⟨Q,hQ,fQ,vQ⟩ := changeBlock T.A⁻¹ unit N inv _ _ right.2.2.2.1 right.2.2.2.2
  refine ⟨⟨P,Q,hP,hQ,fP,fQ⟩,?_,fun z => ⟨vP z,vQ z⟩⟩
  intro x y pt
  obtain ⟨z,l,r,nz,nl,nr,hx,hy⟩ := curveConicGraph D rank d mixed two small e A B left right x y pt
  have live : N.mulVec z≠0 := fun bad => nz ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr inv)) (bad.trans (mulVec_zero _).symm))
  refine ⟨N.mulVec z,l,r,live,nl,nr,?_,?_⟩
  · rw [show x=l • (fun i => eval z ((A i).homogenize 2)) from funext hx,mulVec_smul,←vP]
    exact fun _ => rfl
  · rw [show y=r • (fun i => eval z ((B i).homogenize (d 1))) from funext hy,mulVec_smul,←vQ]
    exact fun _ => rfl

end
end SquareFreeQuintic
