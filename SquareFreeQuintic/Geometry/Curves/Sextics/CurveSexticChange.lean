/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticProjective
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-! Rational changes of projective parameter and their affine restrictions. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Clearing the common scale of a boundary point gives the first column of
a nonsingular rational change of parameter. -/
theorem curveSexticPoleMatrix {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (G : CurveSexticProjectiveChart T D)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) (a : L) (l : ℂ) (rep : ∀ k,x k=l*T.σ k a) :
    ∃ m : Matrix (Fin 2) (Fin 2) ℚ,m 0 0*m 1 1-m 0 1*m 1 0≠0 ∧
      (T.A⁻¹.mulVec x G.i=l*(m 0 0:ℚ) ∧ T.A⁻¹.mulVec x G.j=l*(m 1 0:ℚ)) := by
  let q (k : Fin 5) : ℚ := T.V.repr a k
  have coords : T.A.mulVec (fun k => l*(q k:ℂ))=x := by
    funext k
    have val := congrArg (T.σ k) (T.V.sum_repr a)
    simp only [map_sum,Algebra.smul_def,map_mul,eq_ratCast,map_ratCast] at val
    change (∑ j,T.σ k (T.V j)*(l*(q j:ℂ)))=_
    rw [rep,←val,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; dsimp [q]; ring
  have raw : T.A⁻¹.mulVec x=fun k => l*(q k:ℂ) := by
    rw [←coords,mulVec_mulVec,Matrix.nonsing_inv_mul T.A (show IsUnit T.A.det from Ne.isUnit T.det_ne_zero),one_mulVec]
  have live := (G.points x y pt).1
  by_cases h : q G.i=0
  · have nz : q G.j≠0 := by
      intro h'; simp [raw,h,h'] at live
    exact ⟨!![q G.i,1;q G.j,0],by simpa using nz,congrFun raw _,congrFun raw _⟩
  · exact ⟨!![q G.i,0;q G.j,1],by simpa using h,congrFun raw _,congrFun raw _⟩

/-- Substitute the two affine linear entries of the rational parameter
matrix in a binary form. -/
def curveSexticPullback (m : Matrix (Fin 2) (Fin 2) ℚ) (P : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (m i 0:ℂ)*Polynomial.X+Polynomial.C (m i 1:ℂ)) P

/-- The same polynomial specializes at a complex number and at the generic
parameter in the function field. -/
theorem curveSexticPullbackEval {K : Type*} [Field K] [Algebra ℂ K]
    (m : Matrix (Fin 2) (Fin 2) ℚ) (P : MvPolynomial (Fin 2) ℂ) (t : K) :
    Polynomial.aeval t (curveSexticPullback m P)=
      MvPolynomial.aeval (fun i => (m i 0:K)*t+(m i 1:K)) P := by
  dsimp only [curveSexticPullback]
  rw [←AlgHom.comp_apply,MvPolynomial.comp_aeval]
  simp

/-- The top coefficient is the original value at the first matrix column. -/
theorem curveSexticPullbackDegree (m : Matrix (Fin 2) (Fin 2) ℚ)
    (P : MvPolynomial (Fin 2) ℂ) (h : ℕ) (hom : P.IsHomogeneous h) :
    (curveSexticPullback m P).natDegree≤h ∧ (curveSexticPullback m P).coeff h=
      MvPolynomial.eval ![(m 0 0:ℂ),(m 1 0:ℂ)] P := by
  let M := m.map (algebraMap ℚ ℂ)
  obtain ⟨p,deg,top,ev⟩ := curveAffineBinaryBlock P h hom M
  have ident : p=curveSexticPullback m P := Polynomial.funext fun t => by
    rw [ev]
    have v := curveSexticPullbackEval (K := ℂ) m P t
    rw [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] at v
    rw [v]
    apply congrArg (fun w => MvPolynomial.eval w P)
    funext i; fin_cases i <;> rfl
  exact ident ▸ ⟨deg,top⟩

/-- Base extension from ℚ to ℂ commutes with a rational fractional linear
change of the source coordinate. -/
theorem curveRationalMobius (a b c d : ℚ) (det : a*d-b*c≠0) (r : RatFunc ℚ) :
    TauCeti.ratFuncMapRingHom ℚ ℂ (RatFunc.mobiusAutOf det r)=
      RatFunc.mobiusAutOf (show (a:ℂ)*d-b*c≠0 by exact_mod_cast det) (TauCeti.ratFuncMapRingHom ℚ ℂ r) := by
  let m := TauCeti.ratFuncMapRingHom ℚ ℂ
  let g := RatFunc.mobiusAutOf det
  let h := RatFunc.mobiusAutOf (show (a:ℂ)*d-b*c≠0 by exact_mod_cast det)
  have eqn : m.comp g.toRingHom=h.toRingHom.comp m := by
    apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
    intro p
    change m (g (algebraMap (Polynomial ℚ) (RatFunc ℚ) p))=h (m (algebraMap (Polynomial ℚ) (RatFunc ℚ) p))
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using congrArg₂ (·+·) hp hq
    | monomial n v =>
      simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      simp [g,h,m,RatFunc.mobiusOf_def,←RatFunc.algebraMap_eq_C]
  exact DFunLike.congr_fun eqn r

end
end SquareFreeQuintic
