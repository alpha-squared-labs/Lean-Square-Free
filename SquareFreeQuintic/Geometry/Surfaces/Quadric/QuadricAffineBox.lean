/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Polynomial sections of a split quadric and the degree of a pencil member. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

def quadricAffineBoxExponents (a b : ℕ) : Set (Fin 2 →₀ ℕ) := {k | k 0 ≤ a ∧ k 1 ≤ b}

local notation "boxExponents" => quadricAffineBoxExponents

/-- The affine forms of bihomogeneous sections of bidegree ((a,b)). -/
def quadricAffineBox (a b : ℕ) : Submodule ℂ A := restrictSupport ℂ (boxExponents a b)

private def boxExponentEquiv (a b : ℕ) : boxExponents a b ≃ Fin (a+1) × Fin (b+1) where
  toFun k := ⟨⟨k.val 0,Nat.lt_succ_of_le k.property.1⟩,⟨k.val 1,Nat.lt_succ_of_le k.property.2⟩⟩
  invFun p := ⟨Finsupp.single 0 p.1.val+Finsupp.single 1 p.2.val,by
    change Finsupp.single 0 p.1.val 0+Finsupp.single 1 p.2.val 0 ≤ a ∧
      Finsupp.single 0 p.1.val 1+Finsupp.single 1 p.2.val 1 ≤ b
    simpa using And.intro (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt)⟩
  left_inv k := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

instance quadricAffineBoxFinite (a b : ℕ) : Module.Finite ℂ (quadricAffineBox a b) := by
  let _ := Finite.of_equiv _ (boxExponentEquiv a b).symm
  exact Module.Finite.of_basis (basisRestrictSupport ℂ (boxExponents a b))

theorem quadricAffineBoxRank (a b : ℕ) : finrank ℂ (quadricAffineBox a b) = (a+1)*(b+1) := by
  change finrank ℂ (restrictSupport ℂ (boxExponents a b)) = (a+1)*(b+1)
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ (boxExponents a b)),
    Nat.card_congr (boxExponentEquiv a b)]
  simp

theorem quadricAffineBoxMem (P : A) (a b : ℕ) : P ∈ quadricAffineBox a b ↔ P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b := by
  rw [quadricAffineBox,mem_restrictSupport_iff,degreeOf_eq_sup,degreeOf_eq_sup,Finset.sup_le_iff,Finset.sup_le_iff]
  exact ⟨fun h => ⟨fun _ hw => (h hw).1,fun _ hw => (h hw).2⟩,fun h _ hw => ⟨h.1 _ hw,h.2 _ hw⟩⟩

set_option maxHeartbeats 1000000 in
/-- In a rectangular section space the kernel of reduction modulo a
nonzero polynomial is the rectangle translated by its two degrees. -/
theorem quadricAffineBoxQuotientRank (F : A) (live : F ≠ 0) (a b : ℕ)
    (largeA : F.degreeOf 0 ≤ a) (largeB : F.degreeOf 1 ≤ b) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    finrank ℂ ((quadricAffineBox a b).map q.toLinearMap) +
      (a-F.degreeOf 0+1)*(b-F.degreeOf 1+1) = (a+1)*(b+1) := by
  intro q
  let U := quadricAffineBox a b
  let V := quadricAffineBox (a-F.degreeOf 0) (b-F.degreeOf 1)
  let f := q.toLinearMap.comp U.subtype
  have range : LinearMap.range f = U.map q.toLinearMap := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  let mulF : A →ₗ[ℂ] A :=
    { toFun := fun P => F*P
      map_add' := fun P Q => mul_add F P Q
      map_smul' := fun c P => by
        simp only [Algebra.smul_def,RingHom.id_apply]
        ring }
  have multiply (P : V) : mulF (P:A) ∈ U := by
    apply (quadricAffineBoxMem _ _ _).mpr
    change (F*(P:A)).degreeOf 0 ≤ a ∧ (F*(P:A)).degreeOf 1 ≤ b
    by_cases hz : (P:A)=0
    · simp [hz]
    obtain ⟨h₀,h₁⟩ := (quadricAffineBoxMem _ _ _).mp P.property
    rw [degreeOf_mul_eq live hz,degreeOf_mul_eq live hz]
    omega
  let g : V →ₗ[ℂ] U := (mulF.comp V.subtype).codRestrict U multiply
  have injective : Function.Injective g := by
    intro P Q same
    apply Subtype.ext
    exact mul_left_cancel₀ live (congrArg Subtype.val same)
  have kernel : LinearMap.ker f = LinearMap.range g := by
    ext P
    change Ideal.Quotient.mk (Ideal.span {F}) (P:A)=0 ↔ ∃ Q : V,g Q=P
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨Q,hQ⟩
      have hFQ : F*Q ∈ U := hQ ▸ P.property
      have hV : Q ∈ V := by
        apply (quadricAffineBoxMem _ _ _).mpr
        by_cases h : Q=0
        · simp [h]
        obtain ⟨h₀,h₁⟩ := (quadricAffineBoxMem _ _ _).mp hFQ
        rw [degreeOf_mul_eq live h] at h₀ h₁
        omega
      exact ⟨⟨Q,hV⟩,Subtype.ext hQ.symm⟩
    · rintro ⟨Q,hQ⟩
      exact ⟨Q, (congrArg Subtype.val hQ).symm⟩
  have dims := LinearMap.finrank_range_add_finrank_ker f
  have small : finrank ℂ (LinearMap.range g) = finrank ℂ V := (LinearEquiv.ofInjective g injective).finrank_eq.symm
  rw [range,kernel,small,quadricAffineBoxRank,quadricAffineBoxRank] at dims
  exact dims

end
end SquareFreeQuintic
