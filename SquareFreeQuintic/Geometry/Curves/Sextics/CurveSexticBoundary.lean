/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticGeneric
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveInfinityExistence

/-! The leading vectors of the new chart and exclusion of finite boundary
parameters in the original projective curve. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

theorem curveSexticPullbackAt (m : Matrix (Fin 2) (Fin 2) ℚ) (P : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    (curveSexticPullback m P).eval t=MvPolynomial.eval (fun i => (m i 0:ℂ)*t+(m i 1:ℂ)) P := by
  simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id,MvPolynomial.aeval_def,MvPolynomial.eval₂_id] using curveSexticPullbackEval m P t

/-- After the rational change of source, every conjugate polynomial attains
its prescribed degree. A putative finite boundary point would have the same
left projective parameter as the first column of a nonsingular matrix. -/
theorem curveSexticBoundaryPullback {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (G : CurveSexticProjectiveChart T D)
    (m : Matrix (Fin 2) (Fin 2) ℚ) (det : m 0 0*m 1 1-m 0 1*m 1 0≠0)
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) (nx : ∀ i,x i≠0) (ny : ∀ i,y i≠0)
    (un : ∀ x' y',onBranch D x' y' → (∀ i,x' i^2*y' i=x' 0^2*y' 0) →
      ∃ u v : ℂˣ,∀ i,x' i=(u:ℂ)*x i ∧ y' i=(v:ℂ)*y i)
    (l : ℂ) (pole : T.A⁻¹.mulVec x G.i=l*(m 0 0:ℚ) ∧ T.A⁻¹.mulVec x G.j=l*(m 1 0:ℚ))
    (t : K) (tr : Transcendental ℂ t) (s r : K)
    (rows : ∀ k,Polynomial.aeval t (curveSexticPullback m (G.left k))=s*D.a k ∧
      Polynomial.aeval t (curveSexticPullback m (G.right k))=r*D.b k) :
    (∀ k,(curveSexticPullback m (G.left k)).natDegree=1) ∧
    (∀ k,(curveSexticPullback m (G.right k)).natDegree=4) ∧
    ∀ v : ℂ,∃ i,((curveSexticPullback m (G.left i)).eval v)^2*(curveSexticPullback m (G.right i)).eval v≠
      ((curveSexticPullback m (G.left 0)).eval v)^2*(curveSexticPullback m (G.right 0)).eval v := by
  let a : Fin 2 → ℂ := ![(m 0 0:ℂ),(m 1 0:ℂ)]
  let w := T.A⁻¹.mulVec x
  have first : ![w G.i,w G.j]=l • a := by funext k; fin_cases k <;> first | exact pole.1 | exact pole.2
  obtain ⟨_,left,b,nb,right⟩ := G.points x y pt
  change (∀ k,MvPolynomial.eval ![w G.i,w G.j] (G.left k)=x k) at left
  change (∀ k,y k=b*MvPolynomial.eval ![w G.i,w G.j] (G.right k)) at right
  have full (P : MvPolynomial (Fin 2) ℂ) (d : ℕ) (hom : P.IsHomogeneous d)
      (live : MvPolynomial.eval ![w G.i,w G.j] P≠0) : (curveSexticPullback m P).natDegree=d := by
    obtain ⟨le,top⟩ := curveSexticPullbackDegree m P d hom
    apply le.antisymm (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [top]
    intro dead
    apply live
    rw [first,hom.eval_smul]; change l^d*MvPolynomial.eval a P=0
    rw [show MvPolynomial.eval a P=0 from dead,mul_zero]
  refine ⟨fun k => full _ _ (G.left_degree k) ((left k) ▸ nx k),fun k => full _ _ (G.right_degree k)
    (fun dead => ny k (by rw [right,dead,mul_zero])),?_⟩
  intro v
  let z (i : Fin 2) : ℂ := (m i 0:ℂ)*v+m i 1
  have determinant : (m 0 0:ℂ)*m 1 1-(m 0 1:ℂ)*m 1 0≠0 := by exact_mod_cast det
  have disjoint (h : ℂ) : ¬(z 0=h*(m 0 0:ℂ) ∧ z 1=h*(m 1 0:ℂ)) := by
    rintro ⟨p,q⟩
    apply determinant
    dsimp only [z] at p q
    linear_combination (m 0 0:ℂ)*q-(m 1 0:ℂ)*p
  have zn : z≠0 := fun zero => disjoint 0 (by simp [zero])
  have all (P : MvPolynomial (Fin 2) ℂ) : (curveSexticPullback m P).eval v=MvPolynomial.eval z P :=
    curveSexticPullbackAt .. 
  obtain ⟨i,ni⟩ := G.left_free z zn
  obtain ⟨j,nj⟩ := G.right_free z zn
  have branch := curvePolynomialSpecialization D t tr _ _ s r (fun k => (rows k).1) (fun k => (rows k).2) v
    ⟨i,(all _).trans_ne ni⟩ ⟨j,(all _).trans_ne nj⟩
  by_contra! eqn
  obtain ⟨u,_,same⟩ := un _ _ branch eqn
  have vec : (fun k => MvPolynomial.eval z (G.left k))=(u:ℂ) • x :=
    funext fun k => (all _).symm.trans (same k).1
  have raw := congrArg T.A⁻¹.mulVec vec
  rw [mulVec_smul] at raw
  have h (k) := congrFun raw k
  have p := (G.axes z).1.symm.trans (h G.i)
  have q := (G.axes z).2.symm.trans (h G.j)
  change z 0=(u:ℂ)*T.A⁻¹.mulVec x G.i at p
  change z 1=(u:ℂ)*T.A⁻¹.mulVec x G.j at q
  exact disjoint (u*l) ⟨by rw [p,pole.1,mul_assoc],by rw [q,pole.2,mul_assoc]⟩

end
end SquareFreeQuintic
