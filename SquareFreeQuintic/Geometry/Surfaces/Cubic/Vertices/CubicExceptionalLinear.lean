/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexCrossedRows
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalSeparation
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalSeparation
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Tactic

/-! Independence on the original exceptional chart
when the cofactor system has degree one. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
open scoped Polynomial
noncomputable section

local notation "S" => MvPolynomial (Fin 2) ℂ
local notation "E" => RatFunc ℂ

private def residueChart : S →ₐ[ℂ] E := aeval ![RatFunc.X,1]

private theorem residueChart_C (c : ℂ) : residueChart (C c)=algebraMap ℂ E c :=
  aeval_C _ _

private theorem residueChart_homogenize (f : ℂ[X]) {d : ℕ} (bound : f.natDegree≤d) :
    residueChart (f.homogenize d)=algebraMap ℂ[X] E f := by
  rw [residueChart,Polynomial.aeval_homogenize_of_eq_one bound _ rfl]
  exact RatFunc.aeval_X_left_eq_algebraMap f

private theorem residueHomogeneousZero {f : S} {d : ℕ} (hom : f.IsHomogeneous d)
    (zero : residueChart f=0) : f=0 := by
  let b : Fin 2 → ℂ[X] := ![Polynomial.X,1]
  let g : ℂ[X] →ₐ[ℂ] E := IsScalarTower.toAlgHom ℂ ℂ[X] E
  have coords : (fun i => g (b i))=(![RatFunc.X,1] : Fin 2 → E) := by
    funext i
    fin_cases i
    · exact RatFunc.algebraMap_X
    · exact map_one g
  have comp : g (aeval b f)=residueChart f := by
    rw [comp_aeval_apply,coords,residueChart]
  have val : aeval b f=0 :=
    RatFunc.algebraMap_injective ℂ (comp.trans zero |>.trans (map_zero g).symm)
  simpa only [Polynomial.homogenize_zero] using
    (Polynomial.homogenize_eq_of_isHomogeneous hom val).symm

private theorem independentResidues {ι : Type*} [Fintype ι] (f : ι → S) (d : ℕ)
    (hom : ∀ i,(f i).IsHomogeneous d) (ind : LinearIndependent ℂ f) :
    LinearIndependent ℂ (fun i => residueChart (f i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel i
  have hh : (∑ j,c j • f j).IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro j _
    simpa only [Algebra.smul_def,MvPolynomial.algebraMap_eq] using (hom j).C_mul (c j)
  have hz : ∑ j,c j • f j=0 := residueHomogeneousZero hh (by simpa only [map_sum,map_smul] using rel)
  exact Fintype.linearIndependent_iff.mp ind c hz i

private theorem linearPolynomialDegree (a b : ℂ) :
    (Polynomial.C a+Polynomial.C b*Polynomial.X).natDegree≤1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 800000 in
/-- For a degree-one cofactor system on the actual vertex line, any two
cofactor residues and the three tangent products in the first-order row
are linearly independent. All comparisons use one common right scale. -/
theorem cubicExceptionalLinearIndependence (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p)
    (r : Fin 5 → ℂ[X]) (s : E) (sn : s≠0) (bound : ∀ i,(r i).natDegree≤1)
    (value : ∀ i,algebraMap ℂ[X] E (r i)=s*(Q.right i).coeff 0) :
    ∀ i j : Fin 5,i≠p → j≠p → i≠j →
      LinearIndependent ℂ (![ (Q.right i).coeff 0, (Q.right j).coeff 0] : Fin 2 → E) ∧
      LinearIndependent ℂ (![ (Q.right i).coeff 0*(Q.left i).coeff 1,
        (Q.right j).coeff 0*(Q.left j).coeff 1,
        (Q.right j).coeff 0*(Q.left i).coeff 1] : Fin 3 → E) := by
  let : Field E := inferInstance
  obtain ⟨a,b,forms,minors⟩ := Q.leftLinearForm
  obtain ⟨N,L,initial⟩ := Q.initialPencil
  let e (i : Fin 4) := p.succAbove i
  have en (i) : e i≠p := p.succAbove_ne i
  have inj : Function.Injective e := Fin.succAbove_right_injective
  let A (i : Fin 4) := (Polynomial.C (a (e i))+Polynomial.C (b (e i))*Polynomial.X).homogenize 1
  let B (i : Fin 4) := (r (e i)).homogenize 1
  let l (i : Fin 4) := (Q.left (e i)).coeff 1
  let f (i : Fin 4) := (Q.right (e i)).coeff 0
  let θ := D.θ ∘ e
  have ah (i) : (A i).IsHomogeneous 1 := Polynomial.isHomogeneous_homogenize _
  have bh (i) : (B i).IsHomogeneous 1 := Polynomial.isHomogeneous_homogenize _
  have aVal (i) : residueChart (A i)=l i := by
    dsimp only [A]
    rw [residueChart_homogenize _ (linearPolynomialDegree _ _),map_add,map_mul,
      RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_X,←RatFunc.algebraMap_eq_C]
    exact (forms _ (en i)).symm
  have bVal (i) : residueChart (B i)=s*f i :=
    (residueChart_homogenize _ (bound (e i))).trans (value _)
  have an (i) : A i≠0 := fun h => Q.leftLinear_ne _ (en i) ((aVal i).symm.trans (by rw [h,map_zero]))
  have detZero (i j : Fin 4) (same : Associated (A i) (A j)) :
      a (e i)*b (e j)-b (e i)*a (e j)=0 := by
    obtain ⟨c,_,hc⟩ := linearScale same
    have coef (v : Fin 4) :
        (A v).coeff (Finsupp.single 1 1)=a (e v) ∧ (A v).coeff (Finsupp.single 0 1)=b (e v) := by
      constructor <;> (simp only [A,Polynomial.coeff_homogenize]; simp)
    have h₀ := congrArg (fun q : S => q.coeff (Finsupp.single 1 1)) hc
    have h₁ := congrArg (fun q : S => q.coeff (Finsupp.single 0 1)) hc
    simp only [MvPolynomial.coeff_C_mul,(coef _).1,(coef _).2] at h₀ h₁
    rw [h₀,h₁]
    ring
  have three (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      ¬Associated (A i) (A j) ∨ ¬Associated (A i) (A k) := by
    by_contra! h
    rcases minors (e i) (e j) (e k) (en i) (en j) (en k) (inj.ne ij) (inj.ne ik) (inj.ne jk) with h₁|h₂|h₃
    · exact h₁ (detZero i j h.1)
    · exact h₂ (detZero i k h.2)
    · exact h₃ (detZero j k (h.1.symm.trans h.2))
  have cover (i : Fin 5) (ip : i≠p) : ∃ j,e j=i := by
    obtain ⟨j,hj⟩ := (finSuccAboveEquiv p).surjective ⟨i,ip⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have varies : ∃ i j,B i≠0 ∧ B j≠0 ∧ ¬Associated (B i) (B j) := by
    obtain ⟨i,j,ip,jp,jn,trans⟩ := Q.rightNonconstant
    obtain ⟨u,rfl⟩ := cover i ip
    obtain ⟨v,rfl⟩ := cover j jp
    have un : f u≠0 := by
      intro zero
      apply trans
      change IsAlgebraic ℂ (f u/f v)
      rw [zero,zero_div]
      exact isAlgebraic_zero
    have vn : f v≠0 := jn
    have nz (i) (nz : f i≠0) : B i≠0 := fun h =>
      (mul_ne_zero sn nz) ((bVal i).symm.trans (by rw [h,map_zero]))
    refine ⟨u,v,nz _ un,nz _ vn,fun h => ?_⟩
    obtain ⟨c,_,hc⟩ := linearScale h.symm
    have res := congrArg residueChart hc
    simp only [map_mul,bVal,residueChart_C] at res
    have fc : f u=algebraMap ℂ E c*f v := by
      apply mul_left_cancel₀ sn
      rw [res]
      ring
    exact trans ((div_eq_iff vn).mpr fc ▸ isAlgebraic_algebraMap _)
  have pencil (i j k : Fin 4) :
      C (θ j-θ k)*(A i)^2*B i+C (θ k-θ i)*(A j)^2*B j+C (θ i-θ j)*(A k)^2*B k=0 := by
    refine residueHomogeneousZero (d := 3) ?_ ?_
    · have row (x : ℂ) (t : Fin 4) : (C x*(A t)^2*B t).IsHomogeneous 3 :=
        (((ah t).pow 2).C_mul x).mul (bh t)
      exact ((row _ i).add (row _ j)).add (row _ k)
    · let H (t : Fin 4) := f t*(l t)^2
      let c := algebraMap ℂ E
      have h (t) : H t=N-c (θ t)*L := initial (e t) (en t)
      simp only [map_add,map_mul,map_pow,residueChart_C,aVal,bVal]
      calc
        _ = s*(c (θ j-θ k)*H i+c (θ k-θ i)*H j+c (θ i-θ j)*H k) := by dsimp only [H,c]; ring
        _ = 0 := by simp only [h,map_sub]; ring
  obtain ⟨bn,sep⟩ := exceptionalLinearBlockSeparation θ (D.distinct.comp inj) A B ah bh an three varies pencil
  intro i j ip jp ij
  obtain ⟨u,rfl⟩ := cover i ip
  obtain ⟨v,rfl⟩ := cover j jp
  obtain ⟨aa,bb,_⟩ := sep u v (fun h => ij (congrArg e h))
  have ab := (sep v u (fun h => ij (congrArg e h.symm))).2.2
  obtain ⟨ind₁,ind₂⟩ := exceptionalLinearBlockIndependence (A u) (A v) (B u) (B v)
    (ah u) (ah v) (bh u) (bh v) (an u) (an v) (bn u) (bn v) aa bb (fun h => ab h.symm)
  let g := LinearMap.mulLeft ℂ s
  constructor
  · apply LinearIndependent.of_comp g
    have hom (t : Fin 2) : ((![B u,B v] : Fin 2 → S) t).IsHomogeneous 1 := by
      fin_cases t
      · exact bh u
      · exact bh v
    have h := independentResidues _ 1 hom ind₁
    convert h using 1
    funext t
    fin_cases t <;> exact (bVal _).symm
  · apply LinearIndependent.of_comp g
    have hom (t : Fin 3) : ((![B u*A u,B v*A v,B v*A u] : Fin 3 → S) t).IsHomogeneous 2 := by
      fin_cases t
      · exact (bh u).mul (ah u)
      · exact (bh v).mul (ah v)
      · exact (bh v).mul (ah u)
    have h := independentResidues _ 2 hom ind₂
    convert h using 1
    funext t
    fin_cases t <;>
      simp [g,map_mul,bVal,aVal,←mul_assoc,f,l]

/-- For any triple whose three vertex systems have degree
one, its original section satisfies the crossed shape. -/
theorem cubicCrossedShapeOfLinearVertices (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : sectionEquation D I P 2 1)
    (vertices : ∀ v : Fin 3,∃ Q : CubicExceptionalArc D (I v),Nonempty (CubicExceptionalCofactorSystem Q 1)) :
    cubicCrossedNoSquares P ∧ ∀ i,cubicCrossedPure P i≠0 := by
  classical
  choose Q system using vertices
  have independence (v : Fin 3) :=
    let B := Classical.choice (system v)
    cubicExceptionalLinearIndependence D (I v) (Q v) B.coordinate B.scale B.scale_ne B.bound B.value
  refine cubicCrossedShapeOfVertexProducts D full I P hp Q ?_ ?_
  · intro v
    apply (linearIndependent_equiv (finSuccAboveEquiv v)).mp
    have h := (independence v (I (v.succAbove 0)) (I (v.succAbove 1))
      (I.injective.ne (v.succAbove_ne 0)) (I.injective.ne (v.succAbove_ne 1))
      (I.injective.ne (Fin.succAbove_right_injective.ne (by decide)))).1
    convert h using 1
    funext i
    fin_cases i <;> rfl
  · intro v
    have h₁ : v+1≠v := by fin_cases v <;> decide
    have h₂ : v+2≠v := by fin_cases v <;> decide
    have h₃ : v+1≠v+2 := by fin_cases v <;> decide
    exact (independence v (I (v+1)) (I (v+2)) (I.injective.ne h₁)
      (I.injective.ne h₂) (I.injective.ne h₃)).2

end
end SquareFreeQuintic
