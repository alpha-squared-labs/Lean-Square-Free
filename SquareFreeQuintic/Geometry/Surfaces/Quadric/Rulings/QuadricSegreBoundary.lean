/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPencilRulingDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPencilRulingDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic

/-! Maximal separate degree detects the restriction at either boundary ruling. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "U" => Polynomial ℂ

/-- The ruling coordinate (x) and the transverse parameter (u), with
(u=0) giving the selected boundary ruling. -/
def segreEdgeVector {R : Type*} [MulOneClass R] (i : Fin 2) (x u : R) : Fin 4 → R :=
  if i=0 then ![x,1,x*u,u] else ![x,x*u,1,u]

private theorem segreEdgeValue (i : Fin 2) (F : P) (x : ℂ) :
    let G := aeval (segreEdgeVector i (Polynomial.X:U) 0) F
    G.eval x=aeval (segreEdgeVector i x (0:ℂ)) F := by
  intro G
  change (Polynomial.aeval x : U →ₐ[ℂ] ℂ) (aeval _ F)=_
  rw [comp_aeval_apply]
  apply congrArg (fun w : Fin 4 → ℂ => aeval w F)
  funext j
  fin_cases i <;> fin_cases j <;> simp [segreEdgeVector]

private theorem segreEdgeCoefficient (i : Fin 2) {F : P} {n : ℕ} (degree : F.IsHomogeneous n) (x : ℂ) :
    aeval (segreEdgeVector i x (0:ℂ)) F =
      (quadricPencilRestrict i x (quadricSegreDehomogenize F)).coeff n := by
  let L := quadricPencilRestrict i x (quadricSegreDehomogenize F)
  let G := aeval (segreEdgeVector i (Polynomial.C x) (Polynomial.X:U)) F
  have cap : (quadricSegreDehomogenize F).degreeOf i≤n := by
    apply affineEvaluationDegree _ degree i
    intro j
    have xy : ((X 0*X 1):A).degreeOf i≤1 := (degreeOf_mul_le i ..).trans (by
      fin_cases i <;> simp [degreeOf_X])
    fin_cases j <;> fin_cases i <;> simp_all [quadricAffineSegrePoint,degreeOf_X]
  have Le : L.natDegree≤n := (quadricPencilRestrictDegree i x _).trans cap
  have valueG (s : ℂ) : G.eval s=aeval (segreEdgeVector i x s) F := by
    change (Polynomial.aeval s : U →ₐ[ℂ] ℂ) (aeval _ F)=_
    rw [comp_aeval_apply]
    apply congrArg (fun w : Fin 4 → ℂ => aeval w F)
    funext j
    fin_cases i <;> fin_cases j <;> simp [segreEdgeVector]
  have valueL (s : ℂ) :
      L.eval s=aeval (quadricAffineSegrePoint (fun j => if j=i then s else x)) F := by
    rw [←segreDehomogenizeValue]
    change (Polynomial.aeval s : U →ₐ[ℂ] ℂ) (aeval _ (quadricSegreDehomogenize F))=_
    rw [comp_aeval_apply]
    apply congrArg (fun w : Fin 2 → ℂ => aeval w (quadricSegreDehomogenize F))
    funext j
    by_cases eq : j=i <;> simp [eq]
  have identity : G=L.reflect n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
    intro s hs
    change s≠0 at hs
    change G.eval s=(L.reflect n).eval s
    have geo : segreEdgeVector i x s=s • quadricAffineSegrePoint (fun j => if j=i then s⁻¹ else x) := by
      funext j
      fin_cases i <;> fin_cases j <;> simp [segreEdgeVector,quadricAffineSegrePoint,Pi.smul_apply,smul_eq_mul,hs,
        ← mul_assoc, mul_comm]
    rw [valueG,geo,degree.aeval_smul_of_algebra,smul_eq_mul,←valueL]
    let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
    have reflect := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) s⁻¹ n L Le
    simp only [invOf_eq_inv,inv_inv,Polynomial.eval₂_id,inv_pow] at reflect
    have quotient : (L.reflect n).eval s / s^n = L.eval s⁻¹ := by
      simpa only [div_eq_mul_inv] using reflect
    exact (mul_comm ..).trans ((div_eq_iff (pow_ne_zero n hs)).mp quotient).symm
  have h := congrArg (fun p : U => p.eval 0) identity
  rw [valueG,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_reflect,Polynomial.revAt_zero] at h
  exact h

set_option maxHeartbeats 1000000 in
private theorem axisCoefficientLive (p : A) (i : Fin 2) {n : ℕ} (nz : p≠0) (exactDegree : p.degreeOf i=n) :
    ∃ x : ℂ, (quadricPencilRestrict i x p).coeff n≠0 := by
  let f := polynomialInAxis i
  let Q := f p
  have live : Q≠0 := (map_ne_zero_iff _ f.injective).mpr nz
  have h : Q.natDegree=n := (degreeOf_eq_natDegree i p).symm.trans exactDegree
  have lead : Q.coeff n≠0 := by rw [←h,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr live
  have projection (x : ℂ) :
      quadricPencilRestrict i x p=Q.map (eval (fun _ : {j : Fin 2 // j≠i} => x)) := by
    let T : MvPolynomial {j : Fin 2 // j≠i} ℂ →ₐ[ℂ] ℂ := aeval (fun _ => x)
    have funs : quadricPencilRestrict i x=(Polynomial.mapAlgHom T).comp f.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases same : j=i
      · subst j
        simp [quadricPencilRestrict,f,polynomialInAxis_self]
      · simp [quadricPencilRestrict,f,T,polynomialInAxis_other _ _ same,same]
    have equal : T.toRingHom=eval (fun _ : {j : Fin 2 // j≠i} => x) :=
      RingHom.ext fun g => congrFun (aeval_eq_eval _) g
    rw [←equal]
    exact DFunLike.congr_fun funs p
  by_contra dead
  apply lead
  apply MvPolynomial.funext
  intro z
  let j : {j : Fin 2 // j≠i} := ⟨1-i,by fin_cases i <;> decide⟩
  have single : (fun _ : {j : Fin 2 // j≠i} => z j)=z := by
    funext k
    have unique : ∀ i a b : Fin 2, a≠i → b≠i → a=b := by decide
    have eq : k=j := Subtype.ext (unique i k.val j.val k.property j.property)
    rw [eq]
  have e := not_not.mp (not_exists.mp dead (z j))
  rw [projection,Polynomial.coeff_map,single] at e
  simpa using e

/-- A homogeneous section whose affine degree reaches its weight in one
axis is nonzero on the boundary ruling for that axis. -/
theorem quadricSegreBoundaryLive {F : P} {n : ℕ} (degree : F.IsHomogeneous n) (i : Fin 2)
    (nz : quadricSegreDehomogenize F≠0) (exactDegree : (quadricSegreDehomogenize F).degreeOf i=n) :
    (aeval (segreEdgeVector i (Polynomial.X:U) 0) F)≠0 := by
  obtain ⟨x,lx⟩ := axisCoefficientLive (quadricSegreDehomogenize F) i nz exactDegree
  intro dead
  apply lx
  rw [←segreEdgeCoefficient i degree,←segreEdgeValue i F x,dead,Polynomial.eval_zero]

end
end SquareFreeQuintic
