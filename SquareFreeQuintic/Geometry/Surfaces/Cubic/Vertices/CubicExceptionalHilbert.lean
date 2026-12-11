/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalArc
import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalBlock
import all SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorHilbert
import all SquareFreeQuintic.Geometry.Hilbert.HilbertFiltration
import Mathlib.Tactic

/-! The positive degree of the cofactor system on the exceptional line. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Submodule
open scoped Pointwise
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem cofactorPowersIndependent {E : Type*} [Field E] [Algebra ℂ E] {a b : E}
    (bn : b≠0) (tr : Transcendental ℂ (a/b)) (n : ℕ) :
    LinearIndependent ℂ (fun i : Fin (n+1) => a^i.val*b^(n-i.val)) := by
  let f := LinearMap.mulLeft ℂ (b^n)
  have injective : Function.Injective f := mul_right_injective₀ (pow_ne_zero _ bn)
  have ind := (powers_independent tr (n+1)).map' f (LinearMap.ker_eq_bot.mpr injective)
  have val (i : Fin (n+1)) : f ((a/b)^i.val)=a^i.val*b^(n-i.val) := by
    change b^n*(a/b)^i.val=_
    have h : b^n=b^i.val*b^(n-i.val) := by
      rw [←pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
    rw [h,div_pow]
    field_simp
  exact (funext val) ▸ ind

/-- With the whole cofactor block retained, the restricted linear system
on the exceptional line has at least `n+1` sections in degree `n`.
This gives a positive lower bound for the degree of the pulled-back
hyperplane on the line. -/
theorem cubicExceptionalCofactorHilbert (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p) (n : ℕ) :
    n+1 ≤ biHilbert (fun i => (Q.right i).coeff 0) (fun _ : Fin 5 => 1) n 0 := by
  obtain ⟨i,j,_,_,bn,trans⟩ := Q.rightNonconstant
  let b := fun i => (Q.right i).coeff 0
  let V := span ℂ (biMonomialValues b (fun _ => 1) n 0)
  let B := span ℂ (Set.range b)
  have fin : Module.Finite ℂ V := Module.Finite.of_fg (fg_span (finiteBiMonomials _ _ _ _))
  have includes (k : Fin 5) : b k∈B := subset_span (Set.mem_range_self k)
  have mem (t : Fin (n+1)) : b i^t.val*b j^(n-t.val)∈V := by
    change _∈span ℂ (biMonomialValues _ _ _ _)
    rw [biMonomialSpanPowers,pow_zero,mul_one]
    have h := Submodule.mul_mem_mul (B.pow_mem_pow (includes i) t.val)
      (B.pow_mem_pow (includes j) (n-t.val))
    rwa [←pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp t.isLt)] at h
  let cols (t : Fin (n+1)) : V := ⟨_,mem t⟩
  have ind : LinearIndependent ℂ cols :=
    LinearIndependent.of_comp V.subtype (cofactorPowersIndependent bn trans n)
  simpa only [Fintype.card_fin,biHilbert] using ind.fintype_card_le_finrank

/-- After common factors are removed, the right block on the
exceptional projective line is a base-point-free system of positive
homogeneous degree. This is the local `J E_p ≥ 1` statement. -/
theorem cubicExceptionalCofactorDegree (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p) :
    ∃ (a : Fin 5 → ℂ[X]) (d : ℕ) (s : RatFunc ℂ), 0<d ∧ s≠0 ∧
      (∀ i,algebraMap ℂ[X] (RatFunc ℂ) (a i)=s*(Q.right i).coeff 0) ∧
      (∀ i,(a i).natDegree≤d) ∧ (∃ i,(a i).natDegree=d ∧ a i≠0) ∧
      (∀ i,((a i).homogenize d).IsHomogeneous d) ∧
      (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z ((a i).homogenize d)≠0) := by
  let : Field (RatFunc ℂ) := inferInstance
  obtain ⟨i,j,_,_,jn,trans⟩ := Q.rightNonconstant
  let b := fun i => (Q.right i).coeff 0
  obtain ⟨a,d,s,sn,value,bound,exactDegree,hom,free⟩ := curveRationalBlock b ⟨j,jn⟩
  refine ⟨a,d,s,?_ ,sn,value,bound,exactDegree,hom,free⟩
  by_contra! hz
  have deg : d=0 := Nat.eq_zero_of_le_zero hz
  have const (k : Fin 5) : a k=C ((a k).coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (deg ▸ bound k))
  have val (k : Fin 5) : algebraMap ℂ (RatFunc ℂ) ((a k).coeff 0)=s*b k := by
    have h := value k
    rw [const k,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C] at h
    exact h
  have quotient : b i/b j=algebraMap ℂ (RatFunc ℂ) ((a i).coeff 0/(a j).coeff 0) := by
    rw [map_div₀,val,val]
    exact (mul_div_mul_left _ _ sn).symm
  exact trans (quotient.symm ▸ isAlgebraic_algebraMap _)

/-- A cofactor linear system on an exceptional line, with a common scale
and no base point. An exact affine degree in one row excludes a base point
at infinity. -/
structure CubicExceptionalCofactorSystem {D : Branch K} {p : Fin 5}
    (Q : CubicExceptionalArc D p) (d : ℕ) where
  coordinate : Fin 5 → ℂ[X]
  scale : RatFunc ℂ
  scale_ne : scale≠0
  value : ∀ i,algebraMap ℂ[X] (RatFunc ℂ) (coordinate i)=scale*(Q.right i).coeff 0
  bound : ∀ i,(coordinate i).natDegree≤d
  exactDegree : ∃ i,(coordinate i).natDegree=d ∧ coordinate i≠0
  noCommonRoot : ∀ z : ℂ,∃ i,(coordinate i).eval z≠0

/-- The primitive cofactor system on an actual vertex line has positive degree. -/
theorem cubicExceptionalPositiveSystem (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p) :
    ∃ d,0<d ∧ Nonempty (CubicExceptionalCofactorSystem Q d) := by
  obtain ⟨r,d,s,pos,sn,val,bound,deg,_,free⟩ := cubicExceptionalCofactorDegree D p Q
  refine ⟨d,pos,⟨⟨r,s,sn,val,bound,deg,fun z => ?_⟩⟩⟩
  obtain ⟨i,hi⟩ := free (![z,1] : Fin 2 → ℂ) (by
    intro h
    have hz : (1:ℂ)=0 := congrFun h 1
    exact one_ne_zero hz)
  refine ⟨i,?_⟩
  rw [←MvPolynomial.aeval_eq_eval,
    Polynomial.aeval_homogenize_of_eq_one (bound i) (![z,1] : Fin 2 → ℂ) rfl] at hi
  simpa [Polynomial.aeval_def] using hi

end
end SquareFreeQuintic
