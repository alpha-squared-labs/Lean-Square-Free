/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearField
import all SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis

/-! The line, with the two original coordinate components as parameter. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule IntermediateField Polynomial
noncomputable section

private theorem affineOfTwoSmall (r : RatFunc ℂ) (small : r.num.natDegree≤1)
    (second : (r+RatFunc.X).num.natDegree≤1) :
    ∃ c b : ℂ,r=RatFunc.C c*RatFunc.X+RatFunc.C b := by
  have dvd : r.denom∣(r+RatFunc.X).denom := by
    have neg : (- (RatFunc.X : RatFunc ℂ)).denom=1 := by
      rw [←RatFunc.algebraMap_X,←map_neg,RatFunc.denom_algebraMap]
    have h := RatFunc.denom_add_dvd (r+RatFunc.X) (-RatFunc.X)
    rw [show r+RatFunc.X+ -RatFunc.X = r by abel,neg,mul_one] at h
    exact h
  have zero : r.denom.natDegree=0 := by
    by_contra pos
    have growth := natDegree_mul_X r.denom_ne_zero
    have lt : r.num.natDegree<(r.denom*X).natDegree := by omega
    have deg := natDegree_add_eq_right_of_natDegree_lt lt
    have nz : r.num+r.denom*X≠0 := by intro h; rw [h,natDegree_zero] at deg; omega
    have identity := RatFunc.num_denom_add r RatFunc.X
    rw [RatFunc.num_X,RatFunc.denom_X,mul_one,mul_one] at identity
    have up := natDegree_mul_le (p := (r+RatFunc.X).num) (q := r.denom)
    rw [identity,natDegree_mul nz (RatFunc.denom_ne_zero _),deg] at up
    have lower := natDegree_le_of_dvd dvd (RatFunc.denom_ne_zero _)
    omega
  have den : r.denom=1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom r) zero
  obtain ⟨c,b,linear⟩ := exists_eq_X_add_C_of_natDegree_le_one small
  refine ⟨c,b,?_⟩
  conv_lhs => rw [←r.num_div_denom,den,map_one,div_one,linear,map_add,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C,RatFunc.algebraMap_C]

/-- In an arbitrary invertible coordinate system on the degree-one block,
the chosen two components span every component by *constant* coefficients.
On the line they therefore never vanish simultaneously. -/
theorem curveLinearImage {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (a : Fin 5 → K) (side : (d 0=1 ∧ a=D.a) ∨ (d 1=1 ∧ a=D.b))
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    let z := (U.map (algebraMap ℂ K)).mulVec a
    ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K),z j≠0 ∧ e RatFunc.X=z i/z j ∧
      ∀ k,∃ c b : ℂ,z k=c • z i+b • z j := by
  intro z
  obtain ⟨i,j,e,nz,param⟩ := curveLinearBasisParameter D d mixed a side U unit
  refine ⟨i,j,e,nz,param,fun k => ?_⟩
  let r := e.symm (z k/z j)
  change e RatFunc.X=z i/z j at param
  have spans : span ℂ (Set.range z)=span ℂ (Set.range a) := spanMatrixRows U unit a
  have mem (h) : z h∈span ℂ (Set.range a) := spans ▸ (subset_span (Set.mem_range_self h) : z h∈span ℂ (Set.range z))
  have degree (p : RatFunc ℂ) (w : K) (hw : w∈span ℂ (Set.range a)) (rep : e p=w/z j) :
      p.num.natDegree≤1 := by
    by_cases const : ∃ c,p=RatFunc.C c
    · exact ((RatFunc.eq_C_iff p).mp const).1.trans_le (by decide)
    have tp := p.transcendental_of_ne_C const
    have tr : Transcendental ℂ (w/z j) := rep ▸ fun alg => tp ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp alg)
    have field := curveLinearProjectionField D d mixed w (z j) nz tr (by
      rcases side with ⟨deg,rfl⟩ | ⟨deg,rfl⟩
      · exact Or.inl ⟨deg,hw,mem j⟩
      · exact Or.inr ⟨deg,hw,mem j⟩)
    rw [←rep] at field
    have top : adjoin ℂ {p}=⊤ := by
      have mapped := congrArg (fun F : IntermediateField ℂ K => F.map e.symm.toAlgHom) field
      simpa only [IntermediateField.adjoin_map,Set.image_singleton,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,
        ←AlgHom.fieldRange_eq_map,AlgEquiv.fieldRange_eq_top] using mapped
    have eqn := RatFunc.finrank_eq_max_natDegree p
    rw [top,IntermediateField.finrank_top] at eqn
    exact (le_max_left ..).trans eqn.ge
  have deg := degree r (z k) (mem k) (e.apply_symm_apply _)
  have plus := degree (r+RatFunc.X) (z k+z i) (add_mem (mem k) (mem i)) (by rw [map_add,param,show e r=z k/z j from e.apply_symm_apply _,add_div])
  obtain ⟨c,b,lin⟩ := affineOfTwoSmall r deg plus
  have lifted := congrArg e lin
  change e (e.symm (z k/z j))=_ at lifted
  have scalar (a : ℂ) : e (RatFunc.C a)=algebraMap ℂ K a := e.commutes a
  rw [AlgEquiv.apply_symm_apply,map_add,map_mul,scalar,scalar,param] at lifted
  refine ⟨c,b,?_⟩
  simp only [Algebra.smul_def]
  apply (div_left_inj₀ nz).mp
  rw [lifted,add_div,mul_div_assoc,mul_div_cancel_right₀ _ nz]

private def curveRowForm (U : Matrix (Fin 5) (Fin 5) ℂ) (right : Bool) (k : Fin 5) : BiPoly 5 :=
  ∑ h,MvPolynomial.C (U k h)*MvPolynomial.X (if right then Sum.inr h else Sum.inl h)

private theorem rowAtGeneric {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (U : Matrix (Fin 5) (Fin 5) ℂ) (right : Bool) (k : Fin 5) :
    coneScaleEval D.a D.b (curveRowForm U right k)=
      MvPolynomial.C (((U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)) k)*MvPolynomial.X right := by
  cases right <;> simp [curveRowForm,coneScaleEval,Matrix.mulVec,dotProduct,Finset.sum_mul,←mul_assoc]

private theorem rowAtPoint (x y : Fin 5 → ℂ) (U : Matrix (Fin 5) (Fin 5) ℂ) (right : Bool) (k : Fin 5) :
    MvPolynomial.eval (Sum.elim x y) (curveRowForm U right k)=(U.mulVec (if right then y else x)) k := by
  cases right <;> simp [curveRowForm,Matrix.mulVec,dotProduct]

/-- The same coordinate identities hold on every complex projective point
of the branch. The parameter pair has no common zero, including over infinity. -/
theorem curveLinearImagePoints {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (right : Bool) (deg : (if right then d 1 else d 0)=1)
    (U : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit U.det) :
    let z := (U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
    ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K) (c b : Fin 5 → ℂ),e RatFunc.X=z i/z j ∧
      (∀ k,z k=c k • z i+b k • z j) ∧ ∀ x y : Fin 5 → ℂ,onBranch D x y →
        let w := U.mulVec (if right then y else x)
        (w i≠0 ∨ w j≠0) ∧ ∀ k,w k=c k*w i+b k*w j := by
  classical
  intro z
  obtain ⟨i,j,e,_,param,linear⟩ := curveLinearImage D d mixed (if right then D.b else D.a) (by
    cases right
    · exact Or.inl ⟨deg,rfl⟩
    · exact Or.inr ⟨deg,rfl⟩) U unit
  choose c b eqn using linear
  refine ⟨i,j,e,c,b,param,eqn,?_⟩
  intro x y point w
  have line (k) : w k=c k*w i+b k*w j := by
    let form := curveRowForm U right k-(MvPolynomial.C (c k)*curveRowForm U right i+MvPolynomial.C (b k)*curveRowForm U right j)
    have ker : form∈imageIdeal D (Function.Embedding.refl _) := by
      change coneScaleEval D.a D.b form=0
      simp only [form,map_sub,map_add,map_mul,rowAtGeneric]
      have constant (s : ℂ) : coneScaleEval D.a D.b (MvPolynomial.C s)=MvPolynomial.C (algebraMap ℂ K s) := by simp [coneScaleEval]
      rw [constant,constant,←mul_assoc,←mul_assoc,←add_mul,←map_mul,←map_mul,←map_add]
      have rel := eqn k
      simp only [Algebra.smul_def] at rel
      rw [rel,sub_self]
    have p := point.2.2 form ker
    exact sub_eq_zero.mp (by simpa only [form,map_sub,map_add,map_mul,MvPolynomial.eval_C,rowAtPoint] using p)
  refine ⟨?_,line⟩
  by_contra! zero
  have dead : w=0 := funext fun k => by simp only [line k,zero.1,zero.2,mul_zero,add_zero,Pi.zero_apply]
  have back := congrArg (fun q => U⁻¹.mulVec q) dead
  change U⁻¹.mulVec (U.mulVec (if right then y else x))=_ at back
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec,Matrix.mulVec_zero] at back
  cases right
  · exact point.1 back
  · exact point.2.1 back

end
end SquareFreeQuintic
