/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedConeDegree
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-! A conductor in the graded cone rings bounds the two projective Hilbert
functions up to a fixed shift. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- The homogeneous coordinate ring of a tuple is the image of
substitution by its coordinates times the common polynomial variable. -/
def fibreCentreRayMap {K ι : Type} [Field K] [Algebra ℂ K] (x : ι → K) :
    MvPolynomial ι ℂ →ₐ[ℂ] Polynomial K := aeval fun j => Polynomial.C (x j)*Polynomial.X

private theorem coeffRay {K ι : Type} [Field K] [Algebra ℂ K] (x : ι → K) (P : MvPolynomial ι ℂ) (n : ℕ) :
    (fibreCentreRayMap x P).coeff n=aeval x (homogeneousComponent n P) := by
  let y := fun j => Polynomial.C (x j)*Polynomial.X
  have eqn : fibreCentreRayMap x P=aeval y (map (algebraMap ℂ K) P) := by
    rw [aeval_map_algebraMap]
    rfl
  rw [eqn,coeff_aeval_C_mul_X,←map_homogeneousComponent,eval_map,aeval_def]

theorem fibreCentreRayHomogeneous {K ι : Type} [Field K] [Algebra ℂ K]
    (x : ι → K) (P : MvPolynomial ι ℂ) (n : ℕ) (hom : P.IsHomogeneous n) :
    fibreCentreRayMap x P=Polynomial.C (aeval x P)*Polynomial.X^n := by
  ext k
  rw [coeffRay,Polynomial.coeff_C_mul_X_pow,homogeneousComponent_of_mem hom]
  split_ifs <;> simp_all

/-- The degree of the monic minimal relation bounds the power of a denominator needed to clear the whole algebra. -/
theorem fibreCentreConductorPower {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (A : Subalgebra ℂ R) (v D : R) (hd : D∈A) (num : D*v∈A) (integral : IsIntegral A v) :
    ∀ z∈Algebra.adjoin A ({v} : Set R),D^(minpoly A v).natDegree*z∈A := by
  let M := (minpoly A v).natDegree
  let W : Submodule A R :=
    { carrier := {z | D^M*z∈A}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; change D^M*(x+y)∈A; rw [mul_add]; exact A.add_mem hx hy
      smul_mem' := by
        intro a z h
        change D^M*((a:R)*z)∈A
        rw [mul_left_comm]
        exact A.mul_mem a.property h }
  have all : Submodule.span A (Set.range (fun i : Fin M => v^(i:ℕ)))≤W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D^M*v^(i:ℕ)∈A
    have eqn : D^M*v^(i:ℕ)=D^(M-i)*(D*v)^(i:ℕ) := by
      rw [mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel i.isLt.le]
    exact eqn ▸ A.mul_mem (A.pow_mem hd _) (A.pow_mem num _)
  intro z hz
  apply all (integral.mem_span_pow ?_)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P,hP⟩ := hz
  exact ⟨P,hP.symm⟩

/-- A single denominator clears an entire integral monogenic algebra
when it clears the generator. The exponent depends only on its integral
relation and is independent of the subsequent Hilbert degree. -/
theorem fibreCentreIntegralConductor {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (A : Subalgebra ℂ R) (v D : R) (den : D≠0) (hd : D∈A) (num : D*v∈A) (integral : IsIntegral A v) :
    ∃ g : R,g≠0 ∧ ∀ z∈Algebra.adjoin A ({v} : Set R),g*z∈A :=
  ⟨D^(minpoly A v).natDegree,pow_ne_zero _ den,fibreCentreConductorPower A v D hd num integral⟩

/-- A nonzero conductor from the source cone into the target cone
gives an injective scalar multiplication from each graded source piece
to a target piece with one fixed degree shift. -/
theorem fibreCentreConductorDegreeShift {K ι κ : Type} [Field K] [Algebra ℂ K]
    [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K)
    (g : Polynomial K) (nz : g≠0)
    (clear : ∀ v∈(fibreCentreRayMap x).range,g*v∈(fibreCentreRayMap y).range) :
    ∀ n,Module.finrank ℂ (Submodule.span ℂ (Set.range x)^n : Submodule ℂ K)≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range y)^(n+g.natDegree) : Submodule ℂ K) := by
  let k := g.natDegree
  have live : g.coeff k≠0 := Polynomial.leadingCoeff_ne_zero.mpr nz
  intro n
  let V := Submodule.span ℂ (Set.range x)^n
  let W := Submodule.span ℂ (Set.range y)^(n+k)
  have mapped (a : K) (ha : a∈V) : g.coeff k*a∈W := by
    rw [show V=_ from (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow x n).symm] at ha
    obtain ⟨P,hP,rfl⟩ := ha
    obtain ⟨Q,eqn⟩ := clear _ ⟨P,rfl⟩
    change fibreCentreRayMap y Q=g*fibreCentreRayMap x P at eqn
    rw [fibreCentreRayHomogeneous x P n hP] at eqn
    have coeff := congrArg (fun f : Polynomial K => f.coeff (k+n)) eqn
    rw [←mul_assoc,Polynomial.coeff_mul_X_pow,Polynomial.coeff_mul_C,coeffRay] at coeff
    change g.coeff k*aeval x P∈W
    rw [show W=_ from (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow y (n+k)).symm,←coeff]
    exact ⟨_,(add_comm k n) ▸ homogeneousComponent_isHomogeneous (k+n) Q,rfl⟩
  let f : V →ₗ[ℂ] W :=
    { toFun := fun a => ⟨_,mapped a a.property⟩
      map_add' := fun a b => Subtype.ext (mul_add ..)
      map_smul' := fun r a => Subtype.ext (by change g.coeff k*(r • (a:K))=r • (g.coeff k*(a:K)); rw [mul_smul_comm]) }
  let : Module.Finite ℂ W := Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range y)).pow _)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro a b h
  exact Subtype.ext (mul_left_cancel₀ live (congrArg Subtype.val h))

theorem fibreCentreConductorHilbertBound {K ι κ : Type} [Field K] [Algebra ℂ K]
    [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K)
    (g : Polynomial K) (nz : g≠0)
    (clear : ∀ v∈(fibreCentreRayMap x).range,g*v∈(fibreCentreRayMap y).range) :
    ∃ k : ℕ,∀ n,Module.finrank ℂ (Submodule.span ℂ (Set.range x)^n : Submodule ℂ K)≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range y)^(n+k) : Submodule ℂ K) :=
  ⟨g.natDegree,fibreCentreConductorDegreeShift x y g nz clear⟩

end
end SquareFreeQuintic
