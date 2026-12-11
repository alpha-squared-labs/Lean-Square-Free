/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreBoundary
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricRectangularBezout
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreBoundary
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineRelPrimeCoordinates
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Choosing a split chart containing the time pencil's projective support. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "U" => Polynomial ℂ
local notation "W" => Fin 4 → ℂ
local notation "φ" => quadricSegreDehomogenize

set_option maxHeartbeats 1800000 in
private theorem segrePencilSupport (F G : P) {n : ℕ}
    (df : F.IsHomogeneous n) (dg : G.IsHomogeneous n)
    (fn : φ F≠0) (gn : φ G≠0) (proper : IsRelPrime (φ F) (φ G))
    (degree : ∀ i : Fin 2, max ((φ F).degreeOf i) ((φ G).degreeOf i)=n) :
    ∃ T : Finset W, (∀ w∈T,w≠0) ∧ ∀ z : W, z≠0 → z 0*z 3=z 1*z 2 →
      aeval z F=0 → aeval z G=0 → ∃ w∈T,∃ s : ℂ,s≠0 ∧ z=s • w := by
  classical
  obtain ⟨S,support,_⟩ := quadricRectangularBezoutPoints fn gn proper
  let E (i : Fin 2) := if (φ F).degreeOf i=n then F else G
  let R (i : Fin 2) : U := aeval (segreEdgeVector i (Polynomial.X:U) 0) (E i)
  have rn (i : Fin 2) : R i≠0 := by
    by_cases h : (φ F).degreeOf i=n
    · simpa only [R,E,ite_eq_left h] using quadricSegreBoundaryLive df i fn h
    · have h' : (φ G).degreeOf i=n := by
        have e := max_choice ((φ F).degreeOf i) ((φ G).degreeOf i)
        rw [degree i] at e
        exact (e.resolve_left (Ne.symm h)).symm
      simpa only [R,E,ite_eq_right h] using quadricSegreBoundaryLive dg i gn h'
  let corner : W := ![1,0,0,0]
  let T := (S.image (quadricAffineSegrePoint : (Fin 2 → ℂ) → W)) ∪
    (R 0).roots.toFinset.image (fun x => segreEdgeVector 0 x 0) ∪
    (R 1).roots.toFinset.image (fun x => segreEdgeVector 1 x 0) ∪ {corner}
  refine ⟨T,?_,?_⟩
  · intro w hw
    simp only [T,mem_union,mem_image,mem_singleton] at hw
    rintro h
    rcases hw with ((⟨p,_,rfl⟩|⟨x,_,rfl⟩)|⟨x,_,rfl⟩)|rfl
    · exact (one_ne_zero : (1:ℂ)≠0) (congrFun h 3)
    · exact (one_ne_zero : (1:ℂ)≠0) (congrFun h 1)
    · exact (one_ne_zero : (1:ℂ)≠0) (congrFun h 2)
    · exact (one_ne_zero : (1:ℂ)≠0) (congrFun h 0)
  · intro z zn det nf ng
    have edge (i : Fin 2) (x s : ℂ) (sn : s≠0) (geo : z=s • segreEdgeVector i x 0) :
        x∈(R i).roots.toFinset := by
      have ez : aeval z (E i)=0 := by
        by_cases e : (φ F).degreeOf i=n <;> simp only [E,e,ite_true,ite_false,nf,ng]
      have eh : (E i).IsHomogeneous n := by
        by_cases e : (φ F).degreeOf i=n <;> simp only [E,e,ite_true,ite_false,df,dg]
      rw [geo,eh.aeval_smul_of_algebra,smul_eq_mul] at ez
      rw [Multiset.mem_toFinset,Polynomial.mem_roots (rn i),Polynomial.IsRoot.def]
      exact (segreEdgeValue i (E i) x).trans ((mul_eq_zero.mp ez).resolve_left (pow_ne_zero n sn))
    by_cases pivot : z 3=0
    · have atInfinity : z 1=0 ∨ z 2=0 := mul_eq_zero.mp (by simpa [pivot] using det.symm)
      by_cases p : z 1=0
      · by_cases q : z 2=0
        · have z0 : z 0≠0 := by
            intro zero
            apply zn
            funext j
            fin_cases j <;> assumption
          refine ⟨corner,mem_union_right _ (mem_singleton_self _),z 0,z0,?_⟩
          funext j
          fin_cases j <;> simp [corner,Pi.smul_apply,smul_eq_mul,p,q,pivot]
        · let x := z 0/z 2
          let w := segreEdgeVector 1 x 0
          have geo : z=z 2 • w := by
            funext j
            fin_cases j <;> simp [w,segreEdgeVector,Pi.smul_apply,smul_eq_mul,p,pivot,x,mul_div_cancel₀ _ q]
          exact ⟨w,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (edge 1 x (z 2) q geo))),
            z 2,q,geo⟩
      · have q := atInfinity.resolve_left p
        let x := z 0/z 1
        let w := segreEdgeVector 0 x 0
        have geo : z=z 1 • w := by
          funext j
          fin_cases j <;> simp [w,segreEdgeVector,Pi.smul_apply,smul_eq_mul,q,pivot,x,mul_div_cancel₀ _ p]
        exact ⟨w,mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (edge 0 x (z 1) p geo)))),
          z 1,p,geo⟩
    · let p : Fin 2 → ℂ := ![z 1/z 3,z 2/z 3]
      have eF := (quadricSegreHomogeneousEval df z det pivot).symm.trans nf
      have eG := (quadricSegreHomogeneousEval dg z det pivot).symm.trans ng
      have hS : p∈S := (support p).mpr ⟨by
        rw [←aeval_eq_eval]
        exact (mul_eq_zero.mp eF).resolve_left (pow_ne_zero n pivot),by
        rw [←aeval_eq_eval]
        exact (mul_eq_zero.mp eG).resolve_left (pow_ne_zero n pivot)⟩
      exact ⟨quadricAffineSegrePoint p,mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hS))),
        z 3,pivot,conicSegreAffine z det pivot⟩

private def newSegreCoordinates (x y : ℂ) (w : W) : W :=
  ![w 3,w 2-y*w 3,w 1-x*w 3,w 0-y*w 1-x*w 2+x*y*w 3]

private def newSegreCoordinatesBack (x y : ℂ) (w : W) : W :=
  ![w 3+y*w 2+x*w 1+x*y*w 0,w 2+x*w 0,w 1+y*w 0,w 0]

private def newSegreChart (x y : ℂ) : W ≃ₗ[ℂ] W where
  toFun := newSegreCoordinates x y
  invFun := newSegreCoordinatesBack x y
  left_inv w := by funext j; fin_cases j <;> simp [newSegreCoordinates,newSegreCoordinatesBack]; ring
  right_inv w := by funext j; fin_cases j <;> simp [newSegreCoordinates,newSegreCoordinatesBack]; ring
  map_add' u v := by funext j; fin_cases j <;> simp [newSegreCoordinates,Pi.add_apply] <;> ring
  map_smul' b w := by funext j; fin_cases j <;> simp [newSegreCoordinates,Pi.smul_apply,smul_eq_mul] <;> ring

private theorem newSegreDet (x y : ℂ) (w : W) :
    (newSegreChart x y w) 0*(newSegreChart x y w) 3-(newSegreChart x y w) 1*(newSegreChart x y w) 2=
      w 0*w 3-w 1*w 2 := by
  change w 3*(w 0-y*w 1-x*w 2+x*y*w 3)-(w 2-y*w 3)*(w 1-x*w 3)=_
  ring

private theorem chooseSegrePivot (T : Finset W) (nonzero : ∀ w∈T,w≠0) :
    ∃ x y : ℂ,∀ w∈T,(newSegreChart x y w) 3≠0 := by
  classical
  let pivot (w : W) : A := C (w 0)-C (w 1)*X 1-C (w 2)*X 0+C (w 3)*X 0*X 1
  have live (w : W) (hw : w∈T) : pivot w≠0 := by
    intro zero
    apply nonzero w hw
    have both (a b : ℂ) : w 0-w 1*b-w 2*a+w 3*a*b=0 := by
      simpa [pivot] using congrArg (eval (![a,b] : Fin 2 → ℂ)) zero
    have e₀ := both 0 0
    have e₁ := both 0 1
    have e₂ := both 1 0
    have e₃ := both 1 1
    norm_num at e₀ e₁ e₂ e₃
    funext j
    fin_cases j
    · exact e₀
    · change w 1=0; linear_combination e₀-e₁
    · change w 2=0; linear_combination e₀-e₂
    · change w 3=0; linear_combination e₃+e₀-e₁-e₂
  have prod : (∏ w ∈ T,pivot w)≠0 := Finset.prod_ne_zero_iff.mpr live
  have existsPoint : ∃ p : Fin 2 → ℂ, eval p (∏ w ∈ T,pivot w)≠0 := not_forall.mp (fun h => prod
    (MvPolynomial.funext fun p => by rw [map_zero]; exact h p))
  obtain ⟨p,pn⟩ := existsPoint
  refine ⟨p 0,p 1,fun w hw => ?_⟩
  have pn' : (∏ w ∈ T,eval p (pivot w))≠0 := by
    rw [←map_prod]
    exact pn
  have nonvan := Finset.prod_ne_zero_iff.mp pn' w hw
  change w 0-p 1*w 1-p 0*w 2+p 0*p 1*w 3≠0
  simpa only [pivot,map_add,map_sub,map_mul,eval_C,eval_X,mul_comm, mul_left_comm, mul_assoc] using nonvan

/-- One determinant-preserving change of Segre coordinates puts the complete
intersection of the primitive pencil into a single split chart. -/
theorem quadricSegrePencilBaseChart (F G : P) {n : ℕ}
    (df : F.IsHomogeneous n) (dg : G.IsHomogeneous n)
    (fn : φ F≠0) (gn : φ G≠0) (proper : IsRelPrime (φ F) (φ G))
    (degree : ∀ i : Fin 2, max ((φ F).degreeOf i) ((φ G).degreeOf i)=n) :
    ∃ E : W ≃ₗ[ℂ] W, ∃ T : Finset W,
      (∀ w, E w 0*E w 3-E w 1*E w 2=w 0*w 3-w 1*w 2) ∧
      (∀ w∈T,E w 3≠0) ∧
      ∀ z : W, z≠0 → z 0*z 3=z 1*z 2 → aeval z F=0 → aeval z G=0 →
        ∃ w∈T,∃ s : ℂ,s≠0 ∧ z=s • w := by
  obtain ⟨T,live,cover⟩ := segrePencilSupport F G df dg fn gn proper degree
  obtain ⟨x,y,avoid⟩ := chooseSegrePivot T live
  exact ⟨newSegreChart x y,T,newSegreDet x y,avoid,cover⟩

/-- Finite common affine support rules out a common polynomial curve. -/
theorem quadricAffineProperOfFinite {F G : A} (fn : F≠0) (S : Finset (Fin 2 → ℂ))
    (cover : ∀ p,eval p F=0 → eval p G=0 → p∈S) : IsRelPrime F G := by
  classical
  rintro D ⟨u,fu⟩ ⟨v,gv⟩
  have dn : D≠0 := fun h => fn (by rw [fu,h,zero_mul])
  let f (i : Fin 2) : A := ∏ p ∈ S, (X i-C (p i))
  have fLive (i : Fin 2) : f i≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _ zero
    have eq := congrArg (eval (fun _ : Fin 2 => p i+1)) zero
    simp at eq
  have second (i j : Fin 2) (ij : i≠j) : (f i).degreeOf j=0 := by
    apply Nat.eq_zero_of_le_zero
    calc
      _ ≤ ∑ p ∈ S,(X i-C (p i):A).degreeOf j := degreeOf_prod_le .. 
      _ = 0 := sum_eq_zero fun p _ => Nat.eq_zero_of_le_zero
        ((degreeOf_sub_le ..).trans_eq (by simp [degreeOf_X,Ne.symm ij]))
  have van (i : Fin 2) : f i∈(Ideal.span {D} : Ideal A).radical := by
    rw [←vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro p hp
    have z := hp D (Ideal.mem_span_singleton_self D)
    have atF : eval p F=0 := by rw [fu,←aeval_eq_eval,map_mul,z,zero_mul]
    have atG : eval p G=0 := by rw [gv,←aeval_eq_eval,map_mul,z,zero_mul]
    have pp := cover p atF atG
    rw [show f i=∏ q ∈ S,(X i-C (q i):A) from rfl,map_prod]
    exact Finset.prod_eq_zero pp (by simp)
  apply unitOfZeroAxisDegrees D dn
  intro j
  let i : Fin 2 := 1-j
  have ne : i≠j := by dsimp [i]; fin_cases j <;> decide
  obtain ⟨r,hr⟩ := Ideal.mem_radical_iff.mp (van i)
  obtain ⟨Q,eq⟩ := Ideal.mem_span_singleton.mp hr
  have qn : Q≠0 := fun h => (pow_ne_zero r (fLive i)) (by rw [eq,h,mul_zero])
  have d := congrArg (degreeOf j) eq
  rw [degreeOf_pow_eq _ _ _ (fLive i),second i j ne,mul_zero,degreeOf_mul_eq dn qn] at d
  omega

end
end SquareFreeQuintic
