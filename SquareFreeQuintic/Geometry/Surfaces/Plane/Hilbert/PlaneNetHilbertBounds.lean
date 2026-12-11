/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutFiltration
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-! Plane linear systems with a coprime pencil. The dependence on the first
degree in these estimates determines the mixed Hilbert coefficient. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Submodule
noncomputable section

private abbrev H (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n
private abbrev dim (V : Submodule ℂ (MvPolynomial (Fin 3) ℂ)) := Module.finrank ℂ V

private theorem planePieceDimension (n : ℕ) : 2*dim (H n)=(n+1)*(n+2) := by
  dsimp only [dim,H]
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq,
    show 3+n-1=n+2 by omega,Nat.choose_symm_of_eq_add (show n+2=n+2 by rfl)]
  have b := Nat.choose_succ_right_eq (n+2) 1
  simp only [Nat.choose_one_right] at b
  rw [show n+2-1=n+1 by omega] at b
  nlinarith only [b]

private theorem rangeLower (V : Submodule ℂ (MvPolynomial (Fin 3) ℂ)) (fg : V.FG)
    {h n : ℕ} (f g : MvPolynomial (Fin 3) ℂ) (fv : f ∈ V) (gv : g ∈ V)
    (fnz : f≠0) (gnz : g≠0) (df : f.IsHomogeneous h) (cop : IsRelPrime f g) (s : ℕ) :
    (s+1)*dim (H n) ≤ dim (H n*V^s) + s*dim (H (n-h)) := by
  let piece (j) := H n*V^j
  have finite (j) : Module.Finite ℂ (piece j) :=
    Module.Finite.of_fg ((homogeneousSubmodule_fg (Fin 3) ℂ n).mul (fg.pow j))
  induction s with
  | zero => simp
  | succ s ih =>
    let mult (r : MvPolynomial (Fin 3) ℂ) := LinearMap.mulLeft ℂ r
    let A := (piece s).map (mult f)
    let B := (H n).map (mult (g^(s+1)))
    let C := (H (n-h)).map (mult (g^(s+1)*f))
    let := finite s
    let := finite (s+1)
    have adim : dim A=dim (piece s) :=
      (Submodule.equivMapOfInjective (mult f) (mul_right_injective₀ fnz) _).finrank_eq.symm
    have bdim : dim B=dim (H n) := (Submodule.equivMapOfInjective (mult _) (mul_right_injective₀
      (pow_ne_zero _ gnz)) _).finrank_eq.symm
    have ab : A ⊓ B ≤ C := by
      rintro _ ⟨⟨x,hx,eqn⟩,⟨y,hy,rfl⟩⟩
      change f*x=g^(s+1)*y at eqn
      obtain ⟨z,yz⟩ := (cop.pow_right (n := s+1)).dvd_of_dvd_mul_left (Dvd.intro _ eqn)
      rw [yz] at hy
      refine ⟨z,planeHomogeneousQuotient fnz df hy,?_⟩
      change g^(s+1)*f*z=g^(s+1)*y
      rw [yz,mul_assoc]
    have incl : A ⊔ B ≤ piece (s+1) := by
      apply sup_le
      · rintro _ ⟨x,hx,rfl⟩
        change f*x ∈ H n*V^(s+1)
        rw [mul_comm f,pow_succ,←mul_assoc]
        exact mul_mem_mul hx fv
      · rintro _ ⟨x,hx,rfl⟩
        change g^(s+1)*x ∈ _
        rw [mul_comm]
        exact mul_mem_mul hx (V.pow_mem_pow gv _)
    have both := Submodule.finrank_sup_add_finrank_inf_eq A B
    change dim (A ⊔ B) + dim (A ⊓ B) = dim A+dim B at both
    rw [adim,bdim] at both
    have loss := (Submodule.finrank_mono ab).trans (Submodule.finrank_map_le ..)
    have upper := Submodule.finrank_mono incl
    change dim (A ⊓ B) ≤ dim (H (n-h)) at loss
    change dim (A ⊔ B) ≤ dim (piece (s+1)) at upper
    change dim (A ⊔ B) + dim (A ⊓ B) = dim (piece s)+dim (H n) at both
    change (s+1)*dim (H n) ≤ dim (piece s)+s*dim (H (n-h)) at ih
    change (s+1+1)*dim (H n) ≤ dim (piece (s+1))+(s+1)*dim (H (n-h))
    nlinarith only [ih,both,upper,loss]

/-- Bounds for the full bidegree piece. Two coprime members of the right
system suffice for the lower bound, independent of the remaining generators. -/
theorem planeNetHilbertBounds (V : Submodule ℂ (MvPolynomial (Fin 3) ℂ)) (fg : V.FG)
    {h : ℕ} (degree : V ≤ homogeneousSubmodule (Fin 3) ℂ h)
    (f g : MvPolynomial (Fin 3) ℂ) (fv : f ∈ V) (gv : g ∈ V)
    (fnz : f≠0) (gnz : g≠0) (cop : IsRelPrime f g) (n s : ℕ) (large : h≤n) :
    let r := Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ n * V^s : Submodule ℂ _)
    n^2+2*s*h*n ≤ 2*r+s*h^2 ∧ 2*r ≤ (n+h*s+1)*(n+h*s+2) := by
  intro r
  have lower := rangeLower V fg f g fv gv fnz gnz (degree fv) cop s (n := n)
  have a := planePieceDimension n
  have b := planePieceDimension (n-h)
  have eqn : n-h+h=n := Nat.sub_add_cancel large
  have hdim : 2*dim (H n)+h^2 = 2*dim (H (n-h))+2*h*n+3*h := by
    rw [a,b]; generalize n-h=t at eqn ⊢; rw [←eqn]; ring
  have first : n^2+2*s*h*n ≤ 2*r+s*h^2 := by
    change (s+1)*dim (H n) ≤ r+s*dim (H (n-h)) at lower
    nlinarith only [lower,a,congrArg (s*·) hdim]
  refine ⟨first,?_⟩
  have inc : V^s ≤ H (h*s) := by
    rw [← homogeneousSubmodule_one_pow (σ := Fin 3) (R := ℂ) h] at degree
    dsimp only [H]
    rw [← homogeneousSubmodule_one_pow (σ := Fin 3) (R := ℂ) (h*s),pow_mul]
    exact pow_le_pow_left' degree _
  have sub := (mul_le_mul_right inc (H n)).trans (homogeneousSubmodule_mul n (h*s))
  have rank := Submodule.finrank_mono sub
  change r≤dim (H (n+h*s)) at rank
  rw [←planePieceDimension]; omega

end
end SquareFreeQuintic
