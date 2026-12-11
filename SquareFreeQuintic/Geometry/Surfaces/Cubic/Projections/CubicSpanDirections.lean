/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! Inner projection from the coordinate centres in a putative three-space.
A birational projection to a pair of retained affine forms forces the surface
equation to have degree at most one along their common kernel. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
open scoped Polynomial
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ

private def along (v : Fin 3 → ℂ) : A₃ →ₐ[ℂ] A₃[X] :=
  aeval (fun i => Polynomial.C (X i)+Polynomial.C (C (v i))*Polynomial.X)

private theorem alongX (v : Fin 3 → ℂ) (i : Fin 3) : along v (X i)=
    Polynomial.C (X i)+Polynomial.C (C (v i))*Polynomial.X := aeval_X ..

private theorem valueAtZero (v : Fin 3 → ℂ) (f : A₃) : (along v f).eval 0=f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [alongX,hf]

private theorem alongDerivative (v : Fin 3 → ℂ) (δ : Derivation ℂ A₃ A₃)
    (coordinates : ∀ i,δ (X i)=C (v i)) (f : A₃) :
    (along v f).derivative=along v (δ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [show δ (C c)=0 from δ.map_algebraMap c]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [alongX,Polynomial.derivative_mul,hf,Derivation.leibniz,coordinates,smul_eq_mul]; ring

/-- Let F generate the relations of the three affine coordinates of a surface.
If two retained forms are constant along v and generate the branch field,
then the second derivative of F along v vanishes as a polynomial. -/
theorem cubicSpanProjectionDirection {K : Type*} [Field K] [Algebra ℂ K] (z : Fin 3 → K)
    (F : A₃) (relation : ∀ f,aeval z f=0 → F∣f) (B : Fin 2 → A₃)
    (gen : IntermediateField.adjoin ℂ (Set.range (fun j => aeval z (B j)))=⊤)
    (v : Fin 3 → ℂ) (δ : Derivation ℂ A₃ A₃) (coordinates : ∀ i,δ (X i)=C (v i))
    (fixed : ∀ j,δ (B j)=0) (i : Fin 3) (vi : v i≠0) (zi : z i≠0) : δ (δ F)=0 := by
  let y (j : Fin 2) := aeval z (B j)
  obtain ⟨N,L,value⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y (z i)).mp (gen ▸ trivial)
  have live : aeval y L≠0 := fun h => zi (by simpa [h] using value)
  let num := aeval B N
  let den := aeval B L
  have nval : aeval z num=aeval y N := comp_aeval_apply B (aeval z) N
  have dval : aeval z den=aeval y L := comp_aeval_apply B (aeval z) L
  have nd : den≠0 := fun h => live (by rw [←dval,h,map_zero])
  have imm (f : A₃) (h : δ f=0) : along v f=Polynomial.C f := by
    have der := alongDerivative v δ coordinates f
    rw [h,map_zero] at der
    have eqn := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp der)
    rwa [Polynomial.coeff_zero_eq_eval_zero,valueAtZero] at eqn
  have substitute (G : MvPolynomial (Fin 2) ℂ) : along v (aeval B G)=Polynomial.C (aeval B G) := by
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [hf,hg]
    | mul_X f j hf => simp [hf,imm _ (fixed j)]
  have divides := relation (den*X i-num) (by rw [map_sub,map_mul,aeval_X,nval,dval]; linear_combination (eq_div_iff live).mp value)
  let G := Polynomial.C den*(Polynomial.C (X i)+Polynomial.C (C (v i))*Polynomial.X)-Polynomial.C num
  have trans : along v F∣G := by
    simpa only [map_sub,map_mul,alongX,num,den,substitute,G] using map_dvd (along v) divides
  have first : G.coeff 1=den*C (v i) := by simp [G,Polynomial.coeff_C_mul]
  have nz : G≠0 := fun h => (mul_ne_zero nd (C_ne_zero.mpr vi)) (by simpa [h] using first.symm)
  have degree : G.natDegree≤1 := by
    apply (Polynomial.natDegree_sub_le ..).trans (max_le _ _)
    · apply (Polynomial.natDegree_mul_le ..).trans
      simpa only [Polynomial.natDegree_C,zero_add] using
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by rw [Polynomial.natDegree_C_mul_X _ (C_ne_zero.mpr vi)]))
    · simp
  have lin := (Polynomial.natDegree_le_of_dvd trans nz).trans degree
  have twice := Polynomial.derivative_of_natDegree_zero
    (show (along v F).derivative.natDegree=0 by have := Polynomial.natDegree_derivative_le (along v F); omega)
  rw [alongDerivative v δ coordinates,alongDerivative v δ coordinates] at twice
  simpa only [valueAtZero,Polynomial.eval_zero,Polynomial.coeff_zero] using congrArg (Polynomial.eval 0) twice

end
end SquareFreeQuintic
