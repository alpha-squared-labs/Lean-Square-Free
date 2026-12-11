/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChart
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! The five coordinate conics in normalized tangent-quadric coordinates. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "U" => Polynomial ℂ

/-- Twice the normalized quadratic form in the five coordinates of sum zero. -/
def quadricTangentNormalizedForm {R : Type*} [CommRing R] (x : Fin 5 → R) : R :=
  (∑ j,x j^2) + 2*(∑ j,x j*x (j+1))

private theorem tangentFormShift {R : Type*} [CommRing R] (x : Fin 5 → R) (a : Fin 5) :
    quadricTangentNormalizedForm (x ∘ Equiv.addRight a) = quadricTangentNormalizedForm x := by
  unfold quadricTangentNormalizedForm
  have first : (∑ j,(x ∘ Equiv.addRight a) j^2) = ∑ j,x j^2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun j => x j^2)
  have second : (∑ j,(x ∘ Equiv.addRight a) j*(x ∘ Equiv.addRight a) (j+1)) = ∑ j,x j*x (j+1) := by
    calc
      _ = ∑ j,x (j+a)*x (j+a+1) := by
        apply sum_congr rfl
        intro j _
        change x (j+a)*x (j+1+a) = _
        rw [add_right_comm j 1 a]
      _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun j => x j*x (j+1))
  rw [first,second]

/-- The binary homogeneous parameter vector on `x₃ = 0`. -/
def quadricTangentConicBase {R : Type*} [CommRing R] (u v : R) : Fin 5 → R :=
  ![-v^2,(u+v)^2,-u*(u+v),0,-u*v]

/-- Binary homogeneous parametrization of the coordinate conic `x i = 0`. -/
def quadricTangentConicVector {R : Type*} [CommRing R] (i : Fin 5) (u v : R) : Fin 5 → R :=
  quadricTangentConicBase u v ∘ Equiv.addRight (3-i)

private theorem tangentConicVectorMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i : Fin 5) (u v : R) :
    f ∘ quadricTangentConicVector i u v = quadricTangentConicVector i (f u) (f v) := by
  have base : f ∘ quadricTangentConicBase u v = quadricTangentConicBase (f u) (f v) := by
    funext j
    fin_cases j <;> simp [quadricTangentConicBase]
  exact congrArg (fun x => x ∘ Equiv.addRight (3-i)) base

/-- Each normalized conic parametrization lies on the quadric and its
specified coordinate hyperplane. -/
theorem quadricTangentConicOn {R : Type*} [CommRing R] (i : Fin 5) (u v : R) :
    let x := quadricTangentConicVector i u v
    (∑ j,x j)=0 ∧ quadricTangentNormalizedForm x=0 ∧ x i=0 := by
  intro x
  change (∑ j,(quadricTangentConicBase u v ∘ Equiv.addRight (3-i)) j)=0 ∧
    quadricTangentNormalizedForm (quadricTangentConicBase u v ∘ Equiv.addRight (3-i))=0 ∧
    quadricTangentConicBase u v (i+(3-i))=0
  have sum : (∑ j,(quadricTangentConicBase u v ∘ Equiv.addRight (3-i)) j)=∑ j,quadricTangentConicBase u v j :=
    Equiv.sum_comp (Equiv.addRight (3-i)) (quadricTangentConicBase u v)
  rw [sum,tangentFormShift,show i+(3-i)=3 by abel]
  refine ⟨?_,?_,rfl⟩
  · simp [quadricTangentConicBase,Fin.sum_univ_five]
    ring
  · unfold quadricTangentNormalizedForm
    simp [quadricTangentConicBase,Fin.sum_univ_five]
    ring

private theorem tangentConicBaseForm (x : V) (sum : (∑ j,x j)=0) (zero : x 3=0) :
    quadricTangentNormalizedForm x=2*(x 0*(x 4-x 2)+(x 4)^2) := by
  rw [Fin.sum_univ_five,zero] at sum
  have first : x 1 = -x 0-x 2-x 4 := by linear_combination sum
  unfold quadricTangentNormalizedForm
  simp only [Fin.sum_univ_five,show (0:Fin 5)+1=1 by decide,show (1:Fin 5)+1=2 by decide,
    show (2:Fin 5)+1=3 by decide,show (3:Fin 5)+1=4 by decide,show (4:Fin 5)+1=0 by decide,
    zero,first]
  ring

private theorem tangentConicBaseCovers (x : V) (sum : (∑ j,x j)=0) (zero : x 3=0)
    (form : quadricTangentNormalizedForm x=0) : ∃ s u v : ℂ, x=s • quadricTangentConicBase u v := by
  have eq : x 0*(x 4-x 2)+(x 4)^2=0 := by
    rw [tangentConicBaseForm x sum zero] at form
    linear_combination form/2
  rw [Fin.sum_univ_five,zero] at sum
  by_cases h : x 4-x 2=0
  · let e : ℂ := x 0
    have h4 : x 4=0 := by rw [h,mul_zero,zero_add,pow_eq_zero_iff (by decide : (2:ℕ)≠0)] at eq; exact eq
    have h2 : x 2=0 := (sub_eq_zero.mp h).symm.trans h4
    have h1 : x 1 = -e := by rw [h2,h4] at sum; dsimp only [e]; linear_combination sum
    refine ⟨-e,0,1,?_⟩
    funext j
    fin_cases j <;> simp [quadricTangentConicBase,e,zero,h1,h2,h4,Pi.smul_apply,smul_eq_mul]
  · let s := x 4-x 2
    let v := -x 4/s
    have sv : s*v=-x 4 := mul_div_cancel₀ _ h
    have x0 : x 0=s*(-v^2) := by
      apply (mul_right_inj' h).mp
      change s*x 0 = s*(s*(-v^2))
      have sq := congrArg (fun a : ℂ => a^2) sv
      linear_combination eq+sq
    have x1 : x 1=s*(1+v)^2 := by
      have balance : x 2+x 4= -s-2*(s*v) := by dsimp only [s]; linear_combination 2*sv
      linear_combination sum-x0-balance
    have x2 : x 2=s*(-1*(1+v)) := by dsimp only [s]; linear_combination sv
    refine ⟨s,1,v,?_⟩
    funext j
    fin_cases j <;> simp [quadricTangentConicBase,zero,x0,x1,x2,show x 4=s*(-1*v) by linear_combination sv]

/-- Every normalized vector on the coordinate conic is a multiple of one
of the binary homogeneous parameter vectors. -/
theorem quadricTangentConicCovers (i : Fin 5) (x : V) (sum : (∑ j,x j)=0)
    (form : quadricTangentNormalizedForm x=0) (zero : x i=0) :
    ∃ s u v : ℂ, x=s • quadricTangentConicVector i u v := by
  let y := x ∘ Equiv.addRight (i-3)
  have atThree : y 3=0 := by
    change x (3+(i-3))=0
    rwa [show (3:Fin 5)+(i-3)=i by abel]
  have sumY : (∑ j,y j)=0 := (Equiv.sum_comp (Equiv.addRight (i-3)) x).trans sum
  have formY : quadricTangentNormalizedForm y=0 := (tangentFormShift x (i-3)).trans form
  obtain ⟨s,u,v,cover⟩ := tangentConicBaseCovers y sumY atThree formY
  refine ⟨s,u,v,?_⟩
  funext j
  have val := congrFun cover (j+(3-i))
  change x (j+(3-i)+(i-3))=s*quadricTangentConicBase u v (j+(3-i)) at val
  rw [show j+(3-i)+(i-3)=j by abel] at val
  exact val

/-- Coordinate conic vector in the affine parameter `u=t, v=(1-t)/2`. -/
def quadricTangentConicAffine {R : Type*} [CommRing R] (i : Fin 5) (half t : R) : Fin 5 → R :=
  quadricTangentConicVector i t ((1-t)*half)

/-- A degree-`n` homogeneous left section restricts to the coordinate
conic in the affine parameter `u=t, v=(1-t)/2`. -/
def quadricTangentConicRestriction (i : Fin 5) : B →ₐ[ℂ] U :=
  aeval (quadricTangentConicAffine i (Polynomial.C (1/2:ℂ)) (Polynomial.X : U))

theorem quadricTangentConicRestrictionValue (i : Fin 5) (G : B) (t : ℂ) :
    (quadricTangentConicRestriction i G).eval t=aeval (quadricTangentConicAffine i (1/2:ℂ) t) G := by
  change (Polynomial.aeval t : U →ₐ[ℂ] ℂ) (aeval _ G)=_
  rw [comp_aeval_apply]
  apply congrArg (fun x : V => aeval x G)
  have h := tangentConicVectorMap (Polynomial.evalRingHom t) i (Polynomial.X : U)
    ((1-Polynomial.X)*Polynomial.C (1/2:ℂ))
  simpa [quadricTangentConicAffine,Function.comp_def] using h

/-- Substituting the quadratic coordinate polynomials doubles the
degree bound. -/
theorem quadricTangentConicRestrictionDegree (i : Fin 5) {G : B} {n : ℕ} (hom : G.IsHomogeneous n) :
    (quadricTangentConicRestriction i G).natDegree≤2*n := by
  let a := quadricTangentConicAffine i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)
  have vp : (((1:U)-Polynomial.X)*Polynomial.C (1/2:ℂ)).natDegree≤1 := by
    have hd : ((1:U)-Polynomial.X).natDegree≤1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,add_zero] using hd)
  have xp : ((Polynomial.X:U)+((1-Polynomial.X)*Polynomial.C (1/2:ℂ))).natDegree≤1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) vp)
  have bound (j : Fin 5) : (a j).natDegree≤2 := by
    change (quadricTangentConicBase (Polynomial.X:U) ((1-Polynomial.X)*Polynomial.C (1/2:ℂ)) (j+(3-i))).natDegree≤2
    generalize j+(3-i)=k
    fin_cases k
    · change (-(((1-Polynomial.X)*Polynomial.C (1/2:ℂ))^2)).natDegree ≤ 2
      rw [Polynomial.natDegree_neg]
      exact Polynomial.natDegree_pow_le.trans (by omega)
    · exact Polynomial.natDegree_pow_le.trans (by omega)
    · change ((-Polynomial.X)*(Polynomial.X+((1-Polynomial.X)*Polynomial.C (1/2:ℂ)))).natDegree≤2
      exact Polynomial.natDegree_mul_le.trans (by simpa using Nat.add_le_add (by simp : (-Polynomial.X:U).natDegree≤1) xp)
    · simp [quadricTangentConicBase]
    · change ((-Polynomial.X)*((1-Polynomial.X)*Polynomial.C (1/2:ℂ))).natDegree≤2
      exact Polynomial.natDegree_mul_le.trans (by simpa using Nat.add_le_add (by simp : (-Polynomial.X:U).natDegree≤1) vp)
  change (aeval a G).natDegree≤2*n
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial,Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_prod_le _ _ |>.trans ?_)
  have e : ∑ j∈m.support,m j = n := (hom.degree_eq_sum_deg_support hm).symm
  rw [← e,Finset.mul_sum]
  exact sum_le_sum fun j _ => Polynomial.natDegree_pow_le.trans (by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (m j) (bound j))

set_option maxHeartbeats 1250000 in
/-- Vanishing of the affine restriction implies vanishing on the entire
coordinate conic, including the omitted projective parameter value. -/
theorem quadricTangentConicRestrictionZero (i : Fin 5) {G : B} {n : ℕ} (hom : G.IsHomogeneous n)
    (zero : quadricTangentConicRestriction i G=0) (x : V)
    (sum : (∑ j,x j)=0) (form : quadricTangentNormalizedForm x=0) (on : x i=0) : aeval x G=0 := by
  obtain ⟨s,u,v,cover⟩ := quadricTangentConicCovers i x sum form on
  rw [cover,hom.aeval_smul_of_algebra,smul_eq_mul]
  apply mul_eq_zero_of_right
  have affine (t : ℂ) : aeval (quadricTangentConicAffine i (1/2:ℂ) t) G=0 := by
    rw [← quadricTangentConicRestrictionValue i G t,zero,Polynomial.eval_zero]
  have dense (u v : ℂ) (live : u+2*v≠0) : aeval (quadricTangentConicVector i u v) G=0 := by
    let w := u+2*v
    let t := u/w
    have uEq : w*t=u := mul_div_cancel₀ _ live
    have vEq : w*((1-t)*(1/2:ℂ))=v := by dsimp only [w] at uEq; dsimp only [w]; linear_combination -uEq/2
    have scale : quadricTangentConicVector i u v=w^2 • quadricTangentConicAffine i (1/2:ℂ) t := by
      conv_lhs => rw [← uEq,← vEq]
      funext j
      change quadricTangentConicBase (w*t) (w*((1-t)*(1/2:ℂ))) (j+(3-i)) =
        w^2*quadricTangentConicBase t ((1-t)*(1/2:ℂ)) (j+(3-i))
      generalize j+(3-i)=k
      fin_cases k <;> simp [quadricTangentConicBase] <;> ring
    rw [scale,hom.aeval_smul_of_algebra,affine,smul_zero]
  let R := aeval (quadricTangentConicVector i (Polynomial.C u) (Polynomial.X : U)) G
  have val (t : ℂ) : R.eval t=aeval (quadricTangentConicVector i u t) G := by
    change (Polynomial.aeval t : U →ₐ[ℂ] ℂ) (aeval _ G)=_
    rw [comp_aeval_apply]
    apply congrArg (fun x : V => aeval x G)
    simpa [Function.comp_def] using tangentConicVectorMap (Polynomial.evalRingHom t) i (Polynomial.C u) (Polynomial.X : U)
  have Rzero : R=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (-(u/2))).infinite_compl.mono
    intro t ht
    have live : u+2*t≠0 := fun eq => ht (Set.mem_singleton_iff.mpr (by linear_combination eq/2))
    exact (val t).trans (dense u t live)
  simpa only [Rzero,Polynomial.eval_zero] using (val v).symm

end
end SquareFreeQuintic
