/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricCoordinateJets
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeMemberColumns
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeMemberColumns
import Mathlib.Tactic

/-! Adding the lengths on one coordinate cut by Chinese remaindering. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => Fin 2 → ℂ

private theorem pointIdealsCoprime {x y : P} (ne : x ≠ y) :
    IsCoprime (vanishingIdeal ℂ ({x}:Set P)) (vanishingIdeal ℂ ({y}:Set P)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have different : vanishingIdeal ℂ ({x}:Set P) ≠ vanishingIdeal ℂ ({y}:Set P) := by
    intro eq
    let f : A := X i-C (x i)
    have inside : f ∈ vanishingIdeal ℂ ({x}:Set P) :=
      (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp [f])
    rw [eq] at inside
    have dead := (mem_vanishingIdeal_singleton_iff _ _).mp inside
    simp only [f,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero] at dead
    exact hi dead.symm
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne inferInstance inferInstance different)

private theorem independentJetTarget {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    ∃ b : Fin (∑ j,n j) → (∀ j, quadricJetRing (n j)), LinearIndependent ℂ b := by
  let (j : ι) : Module.Finite ℂ (quadricJetRing (n j)) := (Polynomial.monic_X_pow (n j)).finite_adjoinRoot
  have dimensions : finrank ℂ (∀ j, quadricJetRing (n j)) = ∑ j,n j := by
    rw [Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro j _
    change finrank ℂ (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)^(n j)}) = n j
    rw [finrank_quotient_span_eq_natDegree,Polynomial.natDegree_X_pow]
  exact exists_linearIndependent_of_le_finrank dimensions.ge

set_option maxHeartbeats 1600000 in
/-- Surjective jets supported at distinct points give the sum of their
lengths in the common coordinate cut of one affine time member. -/
theorem quadricCoordinateMemberJetColumns {ι : Type*} [Fintype ι]
    (x : ι → P) (distinct : Function.Injective x) (n : ι → ℕ) (f G : A)
    (jets : ∀ j, ∃ ψ : A →ₐ[ℂ] quadricJetRing (n j), Function.Surjective ψ ∧ ψ f=0 ∧ ψ G=0 ∧
      (vanishingIdeal ℂ ({x j}:Set P))^(n j) ≤ RingHom.ker ψ.toRingHom) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {G})
    ∃ v : Fin (∑ j,n j) → A,
      LinearIndependent ℂ (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span {q f}) (q (v k))) := by
  classical
  choose ψ onto zeroF zeroG contains using jets
  let K (j : ι) := RingHom.ker (ψ j).toRingHom
  have cop : Pairwise (Function.onFun IsCoprime K) := by
    intro i j apart
    have base := pointIdealsCoprime (distinct.ne apart)
    have powers : IsCoprime ((vanishingIdeal ℂ ({x i}:Set P))^(n i))
        ((vanishingIdeal ℂ ({x j}:Set P))^(n j)) := base.pow_left.pow_right
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact top_unique (powers.sup_eq ▸ sup_le_sup (contains i) (contains j))
  let g : A →ₐ[ℂ] (∀ j,quadricJetRing (n j)) := AlgHom.pi ψ
  have all : Function.Surjective g := by
    intro y
    choose p same using fun j => onto j (y j)
    obtain ⟨u,hu⟩ := Ideal.pi_quotient_surjective cop (fun j => Ideal.Quotient.mk (K j) (p j))
    refine ⟨u,funext (fun j => ?_)⟩
    have mem : u-p j ∈ K j := Ideal.Quotient.eq.mp (hu j)
    have kill : ψ j (u-p j)=0 := mem
    rw [map_sub] at kill
    exact (sub_eq_zero.mp kill).trans (same j)
  obtain ⟨b,hb⟩ := independentJetTarget n
  exact liftIndependentCutColumns g all G f (funext zeroG) (funext zeroF) b hb

end
end SquareFreeQuintic
