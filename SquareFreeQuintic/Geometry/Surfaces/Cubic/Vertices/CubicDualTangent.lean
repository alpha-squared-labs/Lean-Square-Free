/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
public import Mathlib.Algebra.DualNumber
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! Tangent vectors of the actual cubic image, tested by its homogeneous ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial TrivSqZeroExt Matrix
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

/-- A complex point with its infinitesimal displacement. -/
def cubicDualPoint (p v : V) : Fin 5 → B := fun i => ⟨p i,v i⟩

private theorem dualProduct (a b : B) : (a*b).snd = a.fst*b.snd+a.snd*b.fst :=
  DualNumber.snd_mul a b

private theorem evalDualFst (p v : V) (F : A) :
    (aeval (cubicDualPoint p v) F).fst=aeval p F := by
  change (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (aeval (cubicDualPoint p v) F)=_
  rw [comp_aeval_apply]
  rfl

private theorem evalDualSnd (p v : V) (F : A) :
    (aeval (cubicDualPoint p v) F).snd=∑ i,v i*aeval p (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add F G hf hg =>
    simp only [map_add,TrivSqZeroExt.snd_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | mul_X F j hf =>
    rw [map_mul,aeval_X,dualProduct,evalDualFst,hf]
    have part (i : Fin 5) : aeval p (pderiv i (F*X j))=
        aeval p (pderiv i F)*p j+(if j=i then aeval p F else 0) := by
      rw [pderiv_mul,map_add,map_mul,map_mul,aeval_X,pderiv_X,Pi.single_apply]
      split_ifs <;> simp
    have last : (∑ i : Fin 5,v i*(if j=i then aeval p F else 0))=v j*aeval p F := by
      simp [mul_ite]
    simp_rw [part,mul_add,←mul_assoc]
    rw [Finset.sum_add_distrib,←Finset.sum_mul,last]
    change aeval p F*v j+(∑ i,v i*aeval p (pderiv i F))*p j=_
    ring

private theorem dualModelCoordinates (M : Matrix (Fin 5) (Fin 5) ℂ) (p v : V) :
    (M.map (algebraMap ℂ B)).mulVec (cubicDualPoint p v)=cubicDualPoint (M.mulVec p) (M.mulVec v) := by
  funext j
  apply TrivSqZeroExt.ext
  · simp only [Matrix.mulVec,dotProduct,TrivSqZeroExt.fst_sum,Matrix.map_apply,TrivSqZeroExt.algebraMap_eq_inl]
    change (∑ i,((inl (M j i) : B)*cubicDualPoint p v i).fst)=∑ i,M j i*p i
    apply Finset.sum_congr rfl
    intro i _
    rw [TrivSqZeroExt.fst_mul]
    rfl
  · simp only [Matrix.mulVec,dotProduct,TrivSqZeroExt.snd_sum,Matrix.map_apply,TrivSqZeroExt.algebraMap_eq_inl]
    change (∑ i,((inl (M j i) : B)*cubicDualPoint p v i).snd)=∑ i,M j i*v i
    apply Finset.sum_congr rfl
    intro i _
    rw [dualProduct]
    change M j i*v i+0*p i=M j i*v i
    simp

/-- The Zariski tangent to the affine cone, using all homogeneous equations
of the actual left image. -/
def cubicAffineTangent (x : Fin 5 → K) (p : V) : Submodule ℂ V :=
  ⨅ (F : A) (n : ℕ) (_ : F.IsHomogeneous n) (_ : aeval x F=0),
    (∑ i : Fin 5,(aeval p (pderiv i F)) • (LinearMap.proj i : V →ₗ[ℂ] ℂ)).ker

private theorem memAffineTangent (x : Fin 5 → K) (p v : V) :
    v∈cubicAffineTangent x p ↔ ∀ (F : A) (n : ℕ),F.IsHomogeneous n → aeval x F=0 →
      ∑ i,v i*aeval p (pderiv i F)=0 := by
  simp [cubicAffineTangent,LinearMap.mem_ker,LinearMap.sum_apply,smul_eq_mul,mul_comm]

/-- A tangent vector at a point of the actual image is equivalent to an
infinitesimal point over the dual numbers. -/
theorem cubicAffineTangent_iff_dual (x : Fin 5 → K) (p v : V)
    (hp : fibreCentreOnProjectedSurface x p) :
    v∈cubicAffineTangent x p ↔
      ∀ (F : A) (n : ℕ),F.IsHomogeneous n → aeval x F=0 → aeval (cubicDualPoint p v) F=0 := by
  rw [memAffineTangent]
  constructor
  · intro hv F n hom zero
    apply TrivSqZeroExt.ext
    · exact (evalDualFst p v F).trans (hp F n hom zero)
    · exact (evalDualSnd p v F).trans (hv F n hom zero)
  · intro hv F n hom zero
    rw [←evalDualSnd,hv F n hom zero]
    rfl

/-- The radial direction belongs to the affine cone tangent. -/
theorem cubicAffineTangent_radial (x : Fin 5 → K) (p : V)
    (hp : fibreCentreOnProjectedSurface x p) : p∈cubicAffineTangent x p := by
  apply (memAffineTangent x p p).mpr
  intro F n hom zero
  have euler := congrArg (aeval p) hom.sum_X_mul_pderiv
  simpa only [map_sum,map_mul,aeval_X,map_nsmul,hp F n hom zero,nsmul_zero] using euler

/-- The direction of an affine line contained in the projected cone belongs
to the tangent at its starting point. -/
theorem cubicTangentOfContainedLine (x : Fin 5 → K) (p v : V)
    (line : ∀ t : ℂ,fibreCentreOnProjectedSurface x (p+t • v)) :
    v∈cubicAffineTangent x p := by
  apply (memAffineTangent x p v).mpr
  intro F n hom zero
  let L := aeval (fun i => Polynomial.C (p i)+Polynomial.C (v i)*Polynomial.X) F
  have identity : L=0 := by
    apply Polynomial.funext
    intro t
    change (aeval (fun i => Polynomial.C (p i)+Polynomial.C (v i)*Polynomial.X) F).eval t=_
    rw [eval_aeval_C_add_C_mul_X,Polynomial.eval_zero,←aeval_eq_eval]
    exact line t F n hom zero
  have derivative := derivative_aeval_C_add_C_mul_X F p v
  change L.derivative=_ at derivative
  rw [identity,Polynomial.derivative_zero] at derivative
  have atZero := congrArg (Polynomial.eval (0:ℂ)) derivative.symm
  rw [eval_aeval_C_add_C_mul_X,Polynomial.eval_zero,zero_smul,add_zero,←aeval_eq_eval] at atZero
  simpa [map_sum,Algebra.smul_def] using atZero

/-- After changing to standard coordinates, an actual infinitesimal point
satisfies the three quadratic equations. -/
theorem cubicTangentModelEquations {x : Fin 5 → K} (frame : CubicModelFrame x) (p v : V)
    (hp : fibreCentreOnProjectedSurface x p) (hv : v∈cubicAffineTangent x p) :
    cubicModelEquations frame.cone (cubicDualPoint (frame.matrix.mulVec p) (frame.matrix.mulVec v)) := by
  rw [←dualModelCoordinates]
  exact cubicModelEquationsOfImage frame _ ((cubicAffineTangent_iff_dual x p v hp).mp hv)

/-- A standard parametrization of the transformed point over dual numbers
gives an actual tangent vector, using the full homogeneous ideal. -/
theorem cubicTangentOfModelPoint {x : Fin 5 → K} (frame : CubicModelFrame x) (p v : V)
    (hp : fibreCentreOnProjectedSurface x p) (a b s u : B)
    (rep : cubicModelPoint frame.cone a b s u=cubicDualPoint (frame.matrix.mulVec p) (frame.matrix.mulVec v)) :
    v∈cubicAffineTangent x p := by
  apply (cubicAffineTangent_iff_dual x p v hp).mpr
  intro F n hom zero
  have value := cubicModelParametricVanishing frame F hom zero a b s u
  rw [rep,←dualModelCoordinates,invertLeft frame.matrix frame.det_ne] at value
  exact value

private theorem productsOnLine (p q : V) (s t : ℂ) (i j k l : Fin 5)
    (atP : p i*p j=p k*p l) (atQ : q i*q j=q k*q l)
    (dual : (cubicDualPoint p q) i*(cubicDualPoint p q) j=(cubicDualPoint p q) k*(cubicDualPoint p q) l) :
    (s • p+t • q) i*(s • p+t • q) j=(s • p+t • q) k*(s • p+t • q) l := by
  have mixed := congrArg (fun w : B => w.snd) dual
  rw [dualProduct,dualProduct] at mixed
  change p i*q j+q i*p j=p k*q l+q k*p l at mixed
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination s^2*atP+s*t*mixed+t^2*atQ

private theorem modelLineOfTangent (cone : Bool) (p q : V)
    (hp : cubicModelEquations cone p) (hq : cubicModelEquations cone q)
    (h : cubicModelEquations cone (cubicDualPoint p q)) (s t : ℂ) :
    cubicModelEquations cone (s • p+t • q) := by
  cases cone
  · refine ⟨?_,productsOnLine p q s t 2 1 3 0 hp.2.1 hq.2.1 h.2.1,
      productsOnLine p q s t 0 4 1 3 hp.2.2 hq.2.2 h.2.2⟩
    simpa only [sq] using productsOnLine p q s t 2 4 3 3 (by simpa only [sq] using hp.1)
      (by simpa only [sq] using hq.1) (by simpa only [sq] using h.1)
  · refine ⟨?_,productsOnLine p q s t 0 3 1 2 hp.2.1 hq.2.1 h.2.1,?_⟩
    · simpa only [sq] using productsOnLine p q s t 0 2 1 1 (by simpa only [sq] using hp.1)
        (by simpa only [sq] using hq.1) (by simpa only [sq] using h.1)
    · simpa only [sq] using productsOnLine p q s t 1 3 2 2 (by simpa only [sq] using hp.2.2)
        (by simpa only [sq] using hq.2.2) (by simpa only [sq] using h.2.2)

/-- A secant line to the actual cubic whose direction at one endpoint is
tangent is contained in the actual cubic. -/
theorem cubicSecantInTangent {x : Fin 5 → K} (frame : CubicModelFrame x) (p q : V)
    (hp : fibreCentreOnProjectedSurface x p) (hq : fibreCentreOnProjectedSurface x q)
    (tangent : q∈cubicAffineTangent x p) :
    ∀ s t : ℂ,fibreCentreOnProjectedSurface x (s • p+t • q) := by
  intro s t
  rw [cubicModelClosedImage frame,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  exact modelLineOfTangent frame.cone _ _ ((cubicModelClosedImage frame p).mp hp)
    ((cubicModelClosedImage frame q).mp hq) (cubicTangentModelEquations frame p q hp tangent) s t

end
end SquareFreeQuintic
