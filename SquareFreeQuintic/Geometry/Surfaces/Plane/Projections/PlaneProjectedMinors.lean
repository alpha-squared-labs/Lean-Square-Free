/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneProjectionRows
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Algebra.MvPolynomial.Division

/-! The three minors of the right-linear rows have no fixed component. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
private abbrev R := MvPolynomial (Fin 3) ℂ
variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem pureLeft (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    (q : R) (mem : rename Sum.inl q ∈ imageIdeal D I) : q=0 := by
  let ev := eval₂Hom (Polynomial.C : K →+* Polynomial K) (fun _ : Bool => (Polynomial.X : Polynomial K))
  change eval₂Hom _ _ (rename Sum.inl q) = 0 at mem
  have van := congrArg ev mem
  rw [map_zero,MvPolynomial.map_eval₂Hom,eval₂Hom_rename] at van
  apply planeBranchConeIndependent D full I
  rw [map_zero,aeval_eq_eval₂Hom]
  refine Eq.trans ?_ van
  apply eval₂Hom_congr
  · ext c; simp [ev,IsScalarTower.algebraMap_apply ℂ K (Polynomial K)]
  · funext i; simp [Function.comp_apply,ev]
  · rfl

private theorem minorsDvd {F H : Fin 3 → R} {q : R} (div : ∀ t,q∣(F ⨯₃ H) t) (i j : Fin 3) :
    q ∣ F i*H j-H i*F j := by
  have d0 := div 0
  have d1 := div 1
  have d2 := div 2
  change q∣F 1*H 2-F 2*H 1 at d0
  change q∣F 2*H 0-F 0*H 2 at d1
  change q∣F 0*H 1-F 1*H 0 at d2
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk] <;> first
    | convert dvd_zero q using 1; ring1
    | convert d0 using 1; ring1
    | convert d1 using 1; ring1
    | convert d2 using 1; ring1
    | convert dvd_neg.mpr d0 using 1; ring1
    | convert dvd_neg.mpr d1 using 1; ring1
    | convert dvd_neg.mpr d2 using 1; ring1

/-- For the actual section, any common divisor of the three minors
divides all three ambient-row entries. The inverse-square
specialization kills the ambient row and keeps the second row nonzero. -/
theorem planeProjectedNetPrimitive (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5)
    {P : BiPoly 3} {l : ℕ} (hp : sectionEquation D I P l 1)
    (c : Fin 3 → ℂ) (H : Fin 3 → MvPolynomial (Fin 3) ℂ) (cn : ∀ i,c i≠0) (sum : (∑ i,c i)=0)
    (row : P=planeRightEquation H)
    (ideal : imageIdeal D I=Ideal.span {planeRightEquation (fun i => C (c i)*X i^2),P}) :
    let F (i) := C (c i)*X i^2
    ∀ q : MvPolynomial (Fin 3) ℂ, (∀ i,q ∣ (F ⨯₃ H) i) → IsUnit q := by
  intro F q div
  let lift := rename (R := ℂ) (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
  let G := planeRightEquation F
  let J := imageIdeal D I
  let Z (i : Fin 3) : R := ∏ j ∈ univ.erase i,X j^2
  let e := aeval (R := ℂ) (Sum.elim (X : Fin 3 → R) Z)
  have elift (f : R) : e (lift f) = f := by
    rw [show e (lift f) = _ from aeval_rename _ _ f]
    exact aeval_X_left_apply f
  have eP : e P ≠ 0 := by
    obtain ⟨_,_,alive,_⟩ := planeBranchRawPencil D full I hp
    have eqn : e P=planeSectionWeight P (fun _ => 1) := by simp [e,Z,planeSectionWeight]
    exact fun z => alive (by rw [←eqn,z,map_zero])
  have eG : e G=0 := by
    simp only [G,planeRightEquation,map_sum,map_mul]
    have ey (j : Fin 3) : e (X (.inr j)) = Z j := aeval_X _ _
    simp only [ey,show ∀ f : R, e (rename Sum.inl f) = f from elift]
    change (∑ i,(C (c i)*X i^2)*Z i)=0
    have cancel (i : Fin 3) : (X i : R)^2*Z i = ∏ j : Fin 3,(X j : R)^2 :=
      Finset.mul_prod_erase univ (fun j : Fin 3 => (X j : R)^2) (mem_univ i)
    simp only [mul_assoc,cancel,← sum_mul,← map_sum,sum,map_zero,zero_mul]
  have prime : J.IsPrime := RingHom.ker_isPrime _
  have any {q : R} (qn : q≠0) (all : ∀ t,q∣(F ⨯₃ H) t) (i) : q ∣ F i := by
    choose h rep using minorsDvd all i
    let T := planeRightEquation h
    have id : lift q*T=lift (F i)*P-lift (H i)*G := by
      simp only [T,G,row,planeRightEquation,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [lift]
      simp only [← mul_assoc,← sub_mul,← map_mul,← map_sub,rep]
    change J = Ideal.span {G,P} at ideal
    have memG : G∈J := ideal ▸ Ideal.subset_span (by simp [G,F])
    have memP : P∈J := ideal ▸ Ideal.subset_span (by simp)
    have joint : lift q*T ∈ J := id ▸ J.sub_mem (J.mul_mem_left _ memP) (J.mul_mem_left _ memG)
    have memT := (prime.mem_or_mem joint).resolve_left (fun hq => qn (pureLeft D full I q hq))
    obtain ⟨u,v,eqn⟩ := Ideal.mem_span_pair.mp (ideal ▸ memT)
    have value := congrArg e id
    simp only [map_mul,map_sub,elift,eG,mul_zero,sub_zero] at value
    have tv := congrArg e eqn
    change e (u*G+v*P)=e T at tv
    simp only [map_add,map_mul,eG,mul_zero,zero_add] at tv
    refine ⟨e v,mul_right_cancel₀ eP ?_⟩
    rw [mul_assoc q,tv,value]
  have cop : IsRelPrime (X (0:Fin 3) : R) (X 1) :=
    (prime_X (i := (0:Fin 3)) (R := ℂ)).irreducible.isRelPrime_iff_not_dvd.mpr (fun h => (by decide : (0:Fin 3) ≠ 1) (X_dvd_X.mp h))
  have qn : q ≠ 0 := by
    intro z
    have all (t) : X (0:Fin 3) ∣ (F ⨯₃ H) t := (dvd_zero _).trans (z ▸ div t)
    have bad := any (X_ne_zero _) all 1
    have := ((cn 1).isUnit.map (C : ℂ →+* R)).dvd_mul_left.mp bad
    exact (by decide : (0:Fin 3) ≠ 1) (X_dvd_X.mp ((prime_X (i := (0:Fin 3)) (R := ℂ)).dvd_of_dvd_pow this))
  exact cop.pow (m := 2) (n := 2)
    (((cn 0).isUnit.map (C : ℂ →+* R)).dvd_mul_left.mp (any qn div 0))
    (((cn 1).isUnit.map (C : ℂ →+* R)).dvd_mul_left.mp (any qn div 1))

end
end SquareFreeQuintic
