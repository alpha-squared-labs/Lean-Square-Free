/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveSinglePoleSlices
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution

/-! Integral block polynomials along the unimodular single-pole slices. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Along an integral affine line the top coefficient of a homogeneous
binary form is its value in the direction of that line. -/
theorem curveAffineBinaryBlock {R : Type*} [CommRing R] (U : MvPolynomial (Fin 2) R) (d : ℕ) (hom : U.IsHomogeneous d)
    (m : Matrix (Fin 2) (Fin 2) R) :
    ∃ p : Polynomial R, p.natDegree≤d ∧
      p.coeff d=MvPolynomial.eval ![m 0 0,m 1 0] U ∧
      ∀ t : R, p.eval t=MvPolynomial.eval ![m 0 0*t+m 0 1,m 1 0*t+m 1 1] U := by
  let g : Polynomial R := MvPolynomial.aeval ![Polynomial.X,1] U
  have orig : g.homogenize d=U := homogenize_eq_of_isHomogeneous hom rfl
  let p := g.homogSubst d m
  have id : p.homogenize d=MvPolynomial.linearSubst m U := by simp only [p,homogenize_homogSubst,orig]
  have direction : m.mulVec ![1,0]=![m 0 0,m 1 0] := by
    funext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have deg : p.natDegree≤d := natDegree_homogSubst_le g d m
  refine ⟨p,deg,?_,?_⟩
  · have s := MvPolynomial.eval_linearSubst m ![1,0] U
    rw [←id,direction] at s
    change MvPolynomial.aeval (![1,0] : Fin 2 → R) (p.homogenize d)=_ at s
    simpa only [aeval_homogenize_one_zero,Algebra.algebraMap_self_apply] using s
  · intro t
    have s := MvPolynomial.eval_linearSubst m ![t,1] U
    rw [←id] at s
    have coords : m.mulVec ![t,1]=![m 0 0*t+m 0 1,m 1 0*t+m 1 1] := by
      funext i; fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [coords] at s
    change MvPolynomial.aeval (![t,1] : Fin 2 → R) (p.homogenize d)=_ at s
    rw [aeval_homogenize_of_eq_one deg _ rfl] at s
    exact s

/-- On each transformed slice one actual integral coordinate attains the block degree. -/
theorem curvePoleCoordinatePolynomials
    (U : Fin 5 → MvPolynomial (Fin 2) ℤ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ) (d : ℕ)
    (hom : ∀ i,(F i).IsHomogeneous d) (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z (F i)≠0)
    (x : ℂ) (nx : x≠0) (lift : ∀ i,MvPolynomial.map (Int.castRingHom ℂ) (U i)=MvPolynomial.C x*F i)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (direction : m 0 0≠0 ∨ m 1 0≠0) :
    ∃ p : Fin 5 → Polynomial ℤ, (∀ i, (p i).natDegree≤d) ∧ (∃ j,(p j).coeff d≠0) ∧
      ∀ i t,(p i).eval t=MvPolynomial.eval ![m 0 0*t+m 0 1,m 1 0*t+m 1 1] (U i) := by
  classical
  let φ := Int.castRingHom ℂ
  have inj : Function.Injective φ := Int.cast_injective
  have integral (i) : (U i).IsHomogeneous d := by
    have h : (MvPolynomial.map φ (U i)).IsHomogeneous d := lift i ▸ (hom i).C_mul x
    intro k nonzero
    apply h
    rw [MvPolynomial.coeff_map]
    simpa only [map_zero] using inj.ne nonzero
  let v : Fin 2 → ℤ := ![m 0 0,m 1 0]
  have complexLive : φ ∘ v ≠ 0 := by
    intro dead
    rcases direction with a|b
    · exact a (inj (show φ (m 0 0)=φ 0 from (congrFun dead 0).trans (map_zero φ).symm))
    · exact b (inj (show φ (m 1 0)=φ 0 from (congrFun dead 1).trans (map_zero φ).symm))
  obtain ⟨j,live⟩ := free (φ ∘ v) complexLive
  have top : MvPolynomial.eval v (U j)≠0 := by
    intro dead
    have skip := congrArg φ dead
    rw [MvPolynomial.map_eval,show MvPolynomial.map φ (U j)=_ from lift j] at skip
    exact (mul_ne_zero nx live) (by simpa using skip)
  choose p degree atTop atInt using fun i => curveAffineBinaryBlock (U i) d (integral i) m
  exact ⟨p,degree,⟨j,atTop j ▸ top⟩,atInt⟩

/-- The leading vector of an integral slice block is nonzero before any
embedding. Hence the block considered as a polynomial in the number field
has the same degree at every complex embedding. The coordinate identity is
kept over the integral basis. -/
theorem curvePoleBlockPolynomial {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (U : Fin 5 → MvPolynomial (Fin 2) ℤ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ) (d : ℕ)
    (hom : ∀ i,(F i).IsHomogeneous d) (free : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z (F i)≠0)
    (x : ℂ) (nx : x≠0) (lift : ∀ i,MvPolynomial.map (Int.castRingHom ℂ) (U i)=MvPolynomial.C x*F i)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (direction : m 0 0≠0 ∨ m 1 0≠0) :
    ∃ P : Polynomial (𝓞 L), P.natDegree=d ∧
      (∀ σ : L →+* ℂ,(P.map (σ.comp (algebraMap (𝓞 L) L))).natDegree=d) ∧
      ∀ t : ℤ, P.eval (t:𝓞 L)=∑ i,(MvPolynomial.eval ![m 0 0*t+m 0 1,m 1 0*t+m 1 1] (U i)) • T.B i := by
  classical
  obtain ⟨p,degree,⟨j,top⟩,atInt⟩ := curvePoleCoordinatePolynomials U F d hom free x nx lift m direction
  let ι := Int.castRingHom (𝓞 L)
  have cast (n : ℤ) : ι n=(n:𝓞 L) := by simp [ι]
  let P : Polynomial (𝓞 L) := ∑ i,Polynomial.C (T.B i)*(p i).map ι
  have bound : P.natDegree≤d := natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le ..).trans (natDegree_map_le.trans (degree i)))
  have nz : P.coeff d≠0 := by
    intro zero
    simp only [P,finsetSum_coeff,coeff_C_mul,coeff_map] at zero
    have dep : ∑ i,(p i).coeff d • T.B i=0 := by
      simpa only [zsmul_eq_mul,mul_comm,cast] using zero
    exact top (Fintype.linearIndependent_iff.mp T.B.linearIndependent _ dep j)
  have full := bound.antisymm (le_natDegree_of_ne_zero nz)
  refine ⟨P,full,fun σ => (natDegree_map_eq_of_injective (f := σ.comp (algebraMap (𝓞 L) L)) (σ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L) L)) P).trans full,?_⟩
  intro t
  have value (i) : ((p i).map ι).eval (t:𝓞 L)=ι (MvPolynomial.eval ![m 0 0*t+m 0 1,m 1 0*t+m 1 1] (U i)) := by
    change ((p i).map ι).eval (ι t)=_
    rw [Polynomial.eval_map_apply,atInt]
  simp only [P,eval_finsetSum,eval_mul,eval_C,value,zsmul_eq_mul,cast]
  apply sum_congr rfl
  intro i _
  exact mul_comm ..

end
end SquareFreeQuintic
