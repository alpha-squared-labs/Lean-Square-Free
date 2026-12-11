/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicExceptionalArc
public import SquareFreeQuintic.Geometry.Sections.Crossed.CubicCrossedSection
import Mathlib.Tactic

/-! The actual vertex blowup equations used
for the first two coefficient rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset
noncomputable section

local notation "E" => RatFunc ℂ
local notation "F" => RatFunc (RatFunc ℂ)
variable {K : Type} [Field K] [Algebra ℂ K]

/-- On the actual blowup chart, the products of the squared left block with
the right block lie in one pencil. Two distinct root values give a common
pair of generators before and after taking coefficients. -/
theorem cubicExceptionalProductPencil (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p)
    (i j : Fin 5) (ij : i≠j) (k : Fin 5) :
    let P (v : Fin 5) := (Q.left v)^2*Q.right v
    P k=algebraMap ℂ E[X] ((D.θ j-D.θ k)/(D.θ j-D.θ i))*P i+
      algebraMap ℂ E[X] ((D.θ k-D.θ i)/(D.θ j-D.θ i))*P j := by
  let : Field F := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  intro P
  let φ := algebraMap ℂ F
  let g := algebraMap E[X] F
  let n := Q.fieldEquiv D.n
  let scale := (n-φ (D.θ 0))*Q.leftScale^2*Q.rightScale
  have value (v : Fin 5) : scale*g (P v)=n-φ (D.θ v) := by
    have h := congrArg Q.fieldEquiv (D.incidence v)
    simp only [map_mul,map_sub,map_pow,AlgEquiv.commutes,Q.leftImage,Q.rightImage,mul_pow] at h
    dsimp only [scale,P,n,g]
    rw [map_mul,map_pow]
    linear_combination h
  have nz : scale≠0 := by
    intro zero
    have v (v : Fin 5) : n=φ (D.θ v) := by
      have h := value v
      rw [zero,zero_mul] at h
      exact sub_eq_zero.mp h.symm
    exact ij (D.distinct (φ.injective ((v i).symm.trans (v j))))
  apply IsFractionRing.injective E[X] F
  simp only [map_add,map_mul,←IsScalarTower.algebraMap_apply]
  apply mul_left_cancel₀ nz
  have row (c : ℂ) (v : Fin 5) : scale*(φ c*g (P v))=φ c*(n-φ (D.θ v)) := by
    rw [←value v]
    ring
  rw [value,mul_add,row,row]
  simp only [map_div₀,map_sub]
  field_simp [sub_ne_zero.mpr (φ.injective.ne (D.distinct.ne ij.symm))]
  ring

private theorem coeffOneMul (f g : E[X]) :
    (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,show Finset.HasAntidiagonal.antidiagonal (1:ℕ)={(0,1),(1,0)} by decide]
  simp

/-- The right coordinate at the blown-up vertex has zero constant and
linear coefficient in the transverse parameter. -/
theorem cubicExceptionalRightSecondOrder (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p) :
    X^2∣Q.right p := by
  classical
  let i := p+1
  let j := p+2
  have ip : i≠p := by fin_cases p <;> decide
  have jp : j≠p := by fin_cases p <;> decide
  have ij : i≠j := by fin_cases p <;> decide
  have vanishes (v : Fin 5) (ne : v≠p) : X∣Q.left v := by
    apply X_dvd_iff.mpr
    rw [Q.leftConstant,Pi.single_eq_of_ne ne,map_zero]
  have h (v : Fin 5) (ne : v≠p) : X^2∣(Q.left v)^2*Q.right v :=
    (pow_dvd_pow_of_dvd (vanishes v ne) _).mul_right _
  have eq := cubicExceptionalProductPencil D p Q i j ij p
  dsimp only at eq
  have divide : X^2∣(Q.left p)^2*Q.right p := by
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (h i ip) _) (dvd_mul_of_dvd_right (h j jp) _)
  apply X_pow_dvd_iff.mpr
  intro m hm
  have h0 : (Q.left p).coeff 0=1 := by rw [Q.leftConstant,Pi.single_eq_same,map_one]
  have h00 : ((Q.left p)^2).coeff 0=1 := by
    change constantCoeff ((Q.left p)^2)=1
    rw [map_pow,constantCoeff_apply,h0,one_pow]
  have rz := Q.rightAtVertex
  have coef := X_pow_dvd_iff.mp divide m hm
  interval_cases m
  · exact rz
  · rw [coeffOneMul,h00,rz,one_mul,mul_zero,add_zero] at coef
    exact coef


private theorem chartSection (D : Branch K) (p : Fin 5) (Q : CubicExceptionalArc D p)
    (I : Fin 3 ↪ Fin 5) (P : BiPoly 3) (hp : sectionEquation D I P 2 1) :
    MvPolynomial.aeval (Sum.elim (Q.left ∘ I) (Q.right ∘ I)) P=0 := by
  let : Field F := inferInstanceAs (Field (RatFunc (RatFunc ℂ)))
  let g := IsScalarTower.toAlgHom ℂ E[X] F
  let e := Q.fieldEquiv.toAlgHom
  let a (i : Fin 3) := g (Q.left (I i))
  let b (i : Fin 3) := g (Q.right (I i))
  have v := congrArg e (sectionAtGenericPoint D I P hp)
  rw [map_zero,MvPolynomial.comp_aeval_apply] at v
  have id : (fun j => e (Sum.elim (D.a ∘ I) (D.b ∘ I) j))=
      Sum.elim (fun i => Q.leftScale*a i) (fun i => Q.rightScale*b i) := by
    funext j
    cases j with
    | inl j => exact Q.leftImage (I j)
    | inr j => exact Q.rightImage (I j)
  rw [id,bidegreeEvalScale P hp.1] at v
  have nz := mul_ne_zero (pow_ne_zero 2 Q.leftScale_ne) (pow_ne_zero 1 Q.rightScale_ne)
  have vanish := (mul_eq_zero.mp v).resolve_left nz
  apply IsFractionRing.injective E[X] F
  change g (MvPolynomial.aeval (Sum.elim (Q.left ∘ I) (Q.right ∘ I)) P)=g 0
  rw [map_zero,MvPolynomial.comp_aeval_apply]
  have id' : (fun j => g (Sum.elim (Q.left ∘ I) (Q.right ∘ I) j))=Sum.elim a b := by
    funext j
    cases j <;> rfl
  rwa [id']

private theorem corner (D : Branch K) (I : Fin 3 ↪ Fin 5) (v : Fin 3)
    (Q : CubicExceptionalArc D (I v)) (i : Fin 3) :
    (Q.left (I i)).coeff 0=(Pi.single v 1 : Fin 3 → E) i := by
  rw [Q.leftConstant]
  by_cases same : i=v
  · subst i
    simp
  · rw [Pi.single_eq_of_ne (I.injective.ne same),Pi.single_eq_of_ne same,map_zero]

/-- Constant row of the actual section at a coordinate vertex. The possible
pure squares in the two other rows are tested against the same right block. -/
theorem cubicExceptionalSectionConstant (D : Branch K) (I : Fin 3 ↪ Fin 5) (v : Fin 3)
    (Q : CubicExceptionalArc D (I v)) (P : BiPoly 3) (hp : sectionEquation D I P 2 1) :
    ∑ i ∈ univ.erase v,(Q.right (I i)).coeff 0 *
      algebraMap ℂ E (cubicCrossedCoefficient P i v v)=0 := by
  classical
  let A := Q.left ∘ I
  let B := Q.right ∘ I
  have eq : ∑ i,B i*cubicCrossedRow (algebraMap ℂ E[X]) P A i=0 := by
    rw [←cubicCrossedEval (algebraMap ℂ E[X]) P hp.1 A B]
    exact chartSection D (I v) Q I P hp
  have val := congrArg (constantCoeff : E[X] →+* E) eq
  have a (i : Fin 3) : constantCoeff (A i)=(Pi.single v 1 : Fin 3 → E) i := corner D I v Q i
  have coeffMap (c : ℂ) : constantCoeff (algebraMap ℂ E[X] c)=algebraMap ℂ E c := by
    change constantCoeff (C (algebraMap ℂ E c))=_
    simp
  have row (i : Fin 3) : constantCoeff (cubicCrossedRow (algebraMap ℂ E[X]) P A i)=
      algebraMap ℂ E (cubicCrossedCoefficient P i v v) := by
    have c1 : (1+1 : Fin 3)=2 := by decide
    have c2 : (1+2 : Fin 3)=0 := by decide
    have c3 : (2+1 : Fin 3)=0 := by decide
    have c4 : (2+2 : Fin 3)=1 := by decide
    simp only [cubicCrossedRow,map_add,map_mul,map_pow,coeffMap,a]
    fin_cases i <;> fin_cases v <;> norm_num [c1,c2,c3,c4,Pi.single_apply]
  simp only [map_sum,map_mul,map_zero,row,constantCoeff_apply] at val
  rw [←add_sum_erase _ _ (mem_univ v),show (B v).coeff 0=0 from Q.rightAtVertex,zero_mul,zero_add] at val
  exact val

/-- Once the other two right residues are independent, the constant row
forces the two corresponding pure-square coefficients to vanish. -/
theorem cubicExceptionalNoSquaresAt (D : Branch K) (I : Fin 3 ↪ Fin 5) (v : Fin 3)
    (Q : CubicExceptionalArc D (I v)) (P : BiPoly 3) (hp : sectionEquation D I P 2 1)
    (independent : LinearIndependent ℂ (fun i : {i : Fin 3 // i≠v} => (Q.right (I i)).coeff 0)) :
    ∀ i ≠ v,cubicCrossedCoefficient P i v v=0 := by
  classical
  let c (i : {i : Fin 3 // i≠v}) := cubicCrossedCoefficient P i.val v v
  have val : ∑ i : {i : Fin 3 // i≠v},c i • (Q.right (I i)).coeff 0=0 := by
    change ∑ i : {i : Fin 3 // i≠v},cubicCrossedCoefficient P i.val v v • (Q.right (I i)).coeff 0=0
    let f (i : Fin 3) : E := cubicCrossedCoefficient P i v v • (Q.right (I i)).coeff 0
    have same : (∑ i ∈ univ.erase v,f i)=(∑ i : {i : Fin 3 // i≠v},f i.val) :=
      Finset.sum_subtype (univ.erase v) (fun i => by simp) f
    change (∑ i : {i : Fin 3 // i≠v},f i.val)=0
    rw [←same]
    simpa only [f,Algebra.smul_def,mul_comm (algebraMap ℂ E _)] using
      cubicExceptionalSectionConstant D I v Q P hp
  intro i ne
  exact Fintype.linearIndependent_iff.mp independent c val ⟨i,ne⟩


set_option maxHeartbeats 800000 in
/-- First-order row at the vertex after the pure squares in the other
rows have vanished. This is the linear identity on the exceptional
line. The right coordinate at the vertex contributes at order two. -/
theorem cubicExceptionalSectionLinear (D : Branch K) (I : Fin 3 ↪ Fin 5) (v : Fin 3)
    (Q : CubicExceptionalArc D (I v)) (P : BiPoly 3) (hp : sectionEquation D I P 2 1)
    (squares : cubicCrossedNoSquares P) :
    let j := v+1
    let k := v+2
    let l (i : Fin 3) := (Q.left (I i)).coeff 1
    let b (i : Fin 3) := (Q.right (I i)).coeff 0
    b j * (algebraMap ℂ E (cubicCrossedCoefficient P j j v) * l j +
      algebraMap ℂ E (cubicCrossedPure P j) * l k) +
    b k * (algebraMap ℂ E (cubicCrossedCoefficient P k k v) * l k +
      algebraMap ℂ E (cubicCrossedPure P k) * l j)=0 := by
  let : Field E := inferInstance
  let A := Q.left ∘ I
  let B := Q.right ∘ I
  have eq : ∑ i,B i*cubicCrossedRow (algebraMap ℂ E[X]) P A i=0 := by
    rw [←cubicCrossedEval (algebraMap ℂ E[X]) P hp.1 A B]
    exact chartSection D (I v) Q I P hp
  have val := congrArg (fun f : E[X] => f.coeff 1) eq
  have a (i : Fin 3) : (A i).coeff 0=(Pi.single v 1 : Fin 3 → E) i := corner D I v Q i
  have b0 : (B v).coeff 0=0 := Q.rightAtVertex
  have b1 : (B v).coeff 1=0 := X_pow_dvd_iff.mp (cubicExceptionalRightSecondOrder D _ Q) 1 (by decide)
  have c0 (c : ℂ) : (algebraMap ℂ E[X] c).coeff 0=algebraMap ℂ E c := by
    change (C (algebraMap ℂ E c)).coeff 0=_
    simp
  have c1 (c : ℂ) : (algebraMap ℂ E[X] c).coeff 1=0 := by
    change (C (algebraMap ℂ E c)).coeff 1=0
    simp
  have p0 (p q : E[X]) : (p*q).coeff 0=p.coeff 0*q.coeff 0 :=
    map_mul (constantCoeff : E[X] →+* E) p q
  have f1 : (1+1 : Fin 3)=2 := by decide
  have f2 : (1+2 : Fin 3)=0 := by decide
  have f3 : (2+1 : Fin 3)=0 := by decide
  have f4 : (2+2 : Fin 3)=1 := by decide
  simp only [finsetSum_coeff,cubicCrossedRow,pow_two,coeffOneMul,p0,coeff_add,c0,c1,a,coeff_zero] at val
  dsimp only [A,B,Function.comp_apply] at val b0 b1
  have s01 := squares 0 1 (by decide)
  have s02 := squares 0 2 (by decide)
  have s10 := squares 1 0 (by decide)
  have s12 := squares 1 2 (by decide)
  have s20 := squares 2 0 (by decide)
  have s21 := squares 2 1 (by decide)
  fin_cases v
  · change (Q.right (I 0)).coeff 0=0 at b0
    change (Q.right (I 0)).coeff 1=0 at b1
    norm_num [Fin.sum_univ_three,f1,f2,f3,f4,Pi.single_apply,b0,b1,s10,s20] at val
    simpa [cubicCrossedPure,f1,f2,f3,f4] using val
  · change (Q.right (I 1)).coeff 0=0 at b0
    change (Q.right (I 1)).coeff 1=0 at b1
    norm_num [Fin.sum_univ_three,f1,f2,f3,f4,Pi.single_apply,b0,b1,s01,s21] at val
    simpa [cubicCrossedPure,f1,f2,f3,f4,add_comm] using val
  · change (Q.right (I 2)).coeff 0=0 at b0
    change (Q.right (I 2)).coeff 1=0 at b1
    norm_num [Fin.sum_univ_three,f1,f2,f3,f4,Pi.single_apply,b0,b1,s02,s12] at val
    simpa [cubicCrossedPure,f1,f2,f3,f4] using val


end
end SquareFreeQuintic
