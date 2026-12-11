/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanProjectionField
public import SquareFreeQuintic.Geometry.Sections.LeftLinear.SurfaceJets
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencil
import TauCeti.Algebra.MvPolynomial.Fin.Two
import Mathlib.Tactic

/-! Quadratic rows and their reciprocal cubic. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

def cubicCrossedExponent (i j k : Fin 3) : (Fin 3 ⊕ Fin 3) →₀ ℕ :=
  Finsupp.single (.inr i) 1 + Finsupp.single (.inl j) 1 + Finsupp.single (.inl k) 1

/-- The coefficient of `b_i a_j a_k` in a section of bidegree (2,1). -/
def cubicCrossedCoefficient (P : BiPoly 3) (i j k : Fin 3) : ℂ :=
  P.coeff (cubicCrossedExponent i j k)

private def columnExponent (c : Fin 18) : (Fin 3 ⊕ Fin 3) →₀ ℕ :=
  cubicCrossedExponent (surfaceMonomial c).1 (surfaceMonomial c).2.1 (surfaceMonomial c).2.2

private theorem tableExhausts : ∀ (I : Fin 3 → Fin 3) (J : Fin 3 → Fin 2),
    (∑ i,(I i).val)=2 → (∑ i,(J i).val)=1 →
    ∃ c : Fin 18, ∀ i,
      (I i).val=(if i=(surfaceMonomial c).2.1 then 1 else 0)+(if i=(surfaceMonomial c).2.2 then 1 else 0) ∧
      (J i).val=(if i=(surfaceMonomial c).1 then 1 else 0) := by decide

private def columnDigits (c : Fin 18) : (Fin 3 → ℕ) × (Fin 3 → ℕ) :=
  (fun i => (if i=(surfaceMonomial c).2.1 then 1 else 0)+(if i=(surfaceMonomial c).2.2 then 1 else 0),
   fun i => if i=(surfaceMonomial c).1 then 1 else 0)

private theorem columnDigitsInjective : Function.Injective columnDigits := by decide

private theorem sectionExpansion (P : BiPoly 3) (hp : bidegree P 2 1) :
    P=∑ c : Fin 18, monomial (columnExponent c) (P.coeff (columnExponent c)) := by
  classical
  have inj : Function.Injective columnExponent := fun c d e =>
    columnDigitsInjective (by
      have h := congrArg (fun m : (Fin 3 ⊕ Fin 3) →₀ ℕ =>
        ((fun i : Fin 3 => m (.inl i)), (fun i : Fin 3 => m (.inr i)))) e
      simpa [columnDigits,columnExponent,cubicCrossedExponent,Finsupp.single_apply,eq_comm] using h)
  ext m
  simp only [coeff_sum,coeff_monomial]
  by_cases existsColumn : ∃ c,m=columnExponent c
  · obtain ⟨c,rfl⟩ := existsColumn
    simp [inj.eq_iff]
  · have vanishes : P.coeff m=0 := by
      by_contra nz
      obtain ⟨hs,ht⟩ := hp m (mem_support_iff.mpr nz)
      let I (i : Fin 3) : Fin 3 := ⟨m (.inl i), Nat.lt_succ_of_le
        (hs ▸ single_le_sum (f := fun j => m (.inl j)) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
      let J (i : Fin 3) : Fin 2 := ⟨m (.inr i), Nat.lt_succ_of_le
        (ht ▸ single_le_sum (f := fun j => m (.inr j)) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
      obtain ⟨c,hc⟩ := tableExhausts I J hs ht
      apply existsColumn
      refine ⟨c,?_⟩
      ext (i|i)
      · simpa [I,columnExponent,cubicCrossedExponent,Finsupp.single_apply,eq_comm] using (hc i).1
      · simpa [J,columnExponent,cubicCrossedExponent,Finsupp.single_apply,eq_comm] using (hc i).2
    simp [vanishes,show ∀ c,columnExponent c≠m from fun c hc => existsColumn ⟨c,hc.symm⟩]

/-- The terms of a quadratic row, with the other two columns in cyclic order. -/
def cubicCrossedRow {R : Type*} [CommRing R] (φ : ℂ →+* R) (P : BiPoly 3)
    (a : Fin 3 → R) (i : Fin 3) : R :=
  φ (cubicCrossedCoefficient P i i i)*a i^2 +
  φ (cubicCrossedCoefficient P i i (i+1))*a i*a (i+1) +
  φ (cubicCrossedCoefficient P i i (i+2))*a i*a (i+2) +
  φ (cubicCrossedCoefficient P i (i+1) (i+1))*a (i+1)^2 +
  φ (cubicCrossedCoefficient P i (i+2) (i+2))*a (i+2)^2 +
  φ (cubicCrossedCoefficient P i (i+1) (i+2))*a (i+1)*a (i+2)

private theorem coefficientSwap (P : BiPoly 3) (i j k : Fin 3) :
    cubicCrossedCoefficient P i j k=cubicCrossedCoefficient P i k j := by
  unfold cubicCrossedCoefficient cubicCrossedExponent
  rw [add_right_comm]

set_option maxHeartbeats 650000 in
/-- Evaluation of all three rows of the original section. -/
theorem cubicCrossedEval {R : Type*} [CommRing R] (φ : ℂ →+* R) (P : BiPoly 3)
    (hp : bidegree P 2 1) (a b : Fin 3 → R) :
    eval₂Hom φ (Sum.elim a b) P=∑ i,b i*cubicCrossedRow φ P a i := by
  conv_lhs => rw [sectionExpansion P hp]
  have value (c : Fin 18) : eval₂Hom φ (Sum.elim a b)
      (monomial (columnExponent c) (P.coeff (columnExponent c)))=
        φ (cubicCrossedCoefficient P (surfaceMonomial c).1 (surfaceMonomial c).2.1 (surfaceMonomial c).2.2)*
          (b (surfaceMonomial c).1*a (surfaceMonomial c).2.1*a (surfaceMonomial c).2.2) := by
    rw [eval₂Hom_monomial]
    change _ * ((cubicCrossedExponent (surfaceMonomial c).1 (surfaceMonomial c).2.1
      (surfaceMonomial c).2.2).prod fun i e => Sum.elim a b i ^ e) = _
    have singleton (i : Fin 3 ⊕ Fin 3) :
        (Finsupp.single i (1:ℕ)).prod (fun k e => Sum.elim a b k ^ e)=Sum.elim a b i := by
      rw [Finsupp.prod_single_index (h := fun k e => Sum.elim a b k ^ e) (pow_zero _),pow_one]
    simp only [cubicCrossedExponent, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), singleton, Sum.elim_inl, Sum.elim_inr]
    rfl
  simp only [map_sum,value]
  have c1 : (1+1 : Fin 3)=2 := by decide
  have c2 : (1+2 : Fin 3)=0 := by decide
  have c3 : (2+1 : Fin 3)=0 := by decide
  have c4 : (2+2 : Fin 3)=1 := by decide
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,surfaceMonomial,cubicCrossedRow,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,add_zero,
    zero_add,c1,c2,c3,c4]
  rw [coefficientSwap P 1 1 0,coefficientSwap P 1 2 0,
    coefficientSwap P 2 2 0,coefficientSwap P 2 2 1]
  ring

/-- Each right-coordinate row has zero coefficient on the squares of the other two left coordinates. -/
def cubicCrossedNoSquares (P : BiPoly 3) : Prop :=
  ∀ i j : Fin 3, i≠j → cubicCrossedCoefficient P i j j=0

/-- The coefficient of the product of the two other left coordinates. -/
def cubicCrossedPure (P : BiPoly 3) (i : Fin 3) : ℂ :=
  cubicCrossedCoefficient P i (i+1) (i+2)

/-- In the reciprocal cubic the coefficient of `u_i²u_j` comes from the
mixed term in row `i` involving the other index. -/
def cubicCrossedMixed (P : BiPoly 3) (i j : Fin 3) : ℂ :=
  cubicCrossedCoefficient P i i (if j=i+1 then i+2 else i+1)

/-- Multiplying by the product of the three reciprocal coordinates gives
this cubic when the three rows have no other-coordinate squares. -/
def cubicCrossedForm (P : BiPoly 3) (w : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, (C (w i*cubicCrossedCoefficient P i i i)*X i*X (i+1)*X (i+2) +
    C (w i*cubicCrossedCoefficient P i i (i+1))*X i^2*X (i+2) +
    C (w i*cubicCrossedCoefficient P i i (i+2))*X i^2*X (i+1) +
    C (w i*cubicCrossedPure P i)*X i^3)

theorem cubicCrossedFormHomogeneous (P : BiPoly 3) (w : Fin 3 → ℂ) :
    (cubicCrossedForm P w).IsHomogeneous 3 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.add
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add
      · exact (((isHomogeneous_X (R := ℂ) i).C_mul _).mul (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
      · exact ((isHomogeneous_X_pow (R := ℂ) i 2).C_mul _).mul (isHomogeneous_X ℂ _)
    · exact ((isHomogeneous_X_pow (R := ℂ) i 2).C_mul _).mul (isHomogeneous_X ℂ _)
  · exact (isHomogeneous_X_pow (R := ℂ) i 3).C_mul _


/-- The pure-cube coefficient of the reciprocal cubic. -/
theorem cubicCrossedFormPureCoeff (P : BiPoly 3) (w : Fin 3 → ℂ) (i : Fin 3) :
    (cubicCrossedForm P w).coeff (Finsupp.single i 3)=w i*cubicCrossedPure P i := by
  have c1 : (1+1 : Fin 3)=2 := by decide
  have c2 : (1+2 : Fin 3)=0 := by decide
  have c3 : (2+1 : Fin 3)=0 := by decide
  have c4 : (2+2 : Fin 3)=1 := by decide
  fin_cases i <;>
    simp only [cubicCrossedForm,Fin.sum_univ_three,c1,c2,c3,c4,X_pow_eq_monomial] <;>
    simp only [X,C_mul_monomial,monomial_mul_monomial,mul_one,AddMonoidAlgebra.coeff_add] <;>
    norm_num [Finsupp.ext_iff,Fin.forall_fin_succ,Finsupp.single_apply]

theorem cubicCrossedFormPureEval (P : BiPoly 3) (w : Fin 3 → ℂ) (i : Fin 3) :
    eval (Pi.single i 1) (cubicCrossedForm P w)=w i*cubicCrossedPure P i := by
  have c1 : (1+1 : Fin 3)=2 := by decide
  have c2 : (1+2 : Fin 3)=0 := by decide
  have c3 : (2+1 : Fin 3)=0 := by decide
  have c4 : (2+2 : Fin 3)=1 := by decide
  fin_cases i <;> norm_num [cubicCrossedForm,Fin.sum_univ_three,c1,c2,c3,c4,Pi.single_apply]

/-- At a coordinate vertex the derivative in a different coordinate detects
the coefficient of the corresponding mixed cubic monomial. -/
theorem cubicCrossedFormMixedCoeff (P : BiPoly 3) (w : Fin 3 → ℂ) (i j : Fin 3) (ne : i≠j) :
    eval (Pi.single i 1) (pderiv j (cubicCrossedForm P w))=w i*cubicCrossedMixed P i j := by
  have c1 : (1+1 : Fin 3)=2 := by decide
  have c2 : (1+2 : Fin 3)=0 := by decide
  have c3 : (2+1 : Fin 3)=0 := by decide
  have c4 : (2+2 : Fin 3)=1 := by decide
  fin_cases i <;> fin_cases j <;> first | contradiction |
    norm_num [cubicCrossedForm,cubicCrossedMixed,Fin.sum_univ_three,c1,c2,c3,c4,pderiv_mul,pderiv_pow,
      pderiv_X,pderiv_C,eval_X,eval_C,Pi.single_apply]

/-- Substitution of the right block using the incidence relation, followed
by normalization in the reciprocal left chart. -/
theorem cubicCrossedTimePencil {K : Type*} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (I : Fin 3 ↪ Fin 5) {P : BiPoly 3}
    (hp : sectionEquation D I P 2 1) (squares : cubicCrossedNoSquares P) :
    let u (i : Fin 3) := D.a (I 0)/D.a (I i)
    let A := cubicCrossedForm P (fun _ => 1)
    let B := cubicCrossedForm P (D.θ ∘ I)
    aeval u A≠0 ∧ aeval u B=D.n*aeval u A := by
  intro u A B
  let a := D.a ∘ I
  let v (i : Fin 3) := (a i)⁻¹
  let φ := algebraMap ℂ K
  let V (w : Fin 3 → ℂ) := eval₂Hom φ (Sum.elim a (fun i => φ (w i)/a i^2)) P
  have live (i : Fin 3) : a i≠0 := (D.unitCoords _).1
  have reciprocal (w : Fin 3 → ℂ) : aeval v (cubicCrossedForm P w)=(∏ i,v i)*V w := by
    rw [show V w=eval₂Hom φ (Sum.elim a (fun i => φ (w i)/a i^2)) P from rfl,
      cubicCrossedEval φ P hp.1,Finset.mul_sum]
    simp only [cubicCrossedForm,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have s1 : i≠i+1 := by fin_cases i <;> decide
    have s2 : i≠i+2 := by fin_cases i <;> decide
    have cyc : (∏ j,v j)=v i*v (i+1)*v (i+2) := by
      rw [Fin.prod_univ_three]
      fin_cases i <;> norm_num [show (1+1 : Fin 3)=2 by decide,show (1+2 : Fin 3)=0 by decide,
        show (2+1 : Fin 3)=0 by decide,show (2+2 : Fin 3)=1 by decide] <;> ring
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,←show φ=algebraMap ℂ K from rfl,
      cubicCrossedPure,cubicCrossedRow,squares i (i+1) s1,squares i (i+2) s2,map_zero,zero_mul,
      add_zero,cyc,v]
    field_simp [live]
  obtain ⟨_,_,ln,nh⟩ := planeBranchRawPencil D full I hp
  have lift (w : Fin 3 → ℂ) : aeval a (planeSectionWeight P w)=(∏ i,a i^2)*V w :=
    weightValue hp.1 w a live
  have un : V (fun _ => 1)≠0 := by
    intro h
    exact ln ((lift _).trans (by rw [h,mul_zero]))
  have vh : V (D.θ ∘ I)=D.n*V (fun _ => 1) := by
    change aeval a (planeSectionWeight P (D.θ ∘ I))=D.n*aeval a (planeSectionWeight P (fun _ => 1)) at nh
    rw [lift,lift] at nh
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (live i)))
    linear_combination nh
  have scale (w : Fin 3 → ℂ) : aeval u (cubicCrossedForm P w)=(a 0)^3*aeval v (cubicCrossedForm P w) := by
    simpa only [u,v,a,Function.comp_apply,div_eq_mul_inv,Pi.smul_def,smul_eq_mul] using
      (cubicCrossedFormHomogeneous P w).aeval_smul_of_algebra v (a 0)
  have nz : (∏ i,v i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (live i))
  change aeval u (cubicCrossedForm P (fun _ => 1))≠0 ∧
    aeval u (cubicCrossedForm P (D.θ ∘ I))=D.n*aeval u (cubicCrossedForm P (fun _ => 1))
  simp_rw [scale,reciprocal]
  exact ⟨mul_ne_zero (pow_ne_zero _ (live 0)) (mul_ne_zero nz un),by rw [vh]; ring⟩


theorem cubicCrossedFibreEquation (P : BiPoly 3) (θ : Fin 3 → ℂ) (v : ℂ) :
    cubicCrossedForm P (fun i => v-θ i)=
      C v*cubicCrossedForm P (fun _ => 1)-cubicCrossedForm P θ := by
  unfold cubicCrossedForm
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub,map_mul,one_mul]
  ring


end
end SquareFreeQuintic
