/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreQuotientDivisor
import Mathlib.Tactic

/-! Descend a pencil divisor through a free neighbourhood of a special fibre. -/

@[expose] public section
namespace SquareFreeQuintic
open Algebra
open scoped TensorProduct
noncomputable section

/-- The principal free neighbourhood, two algebra generators and a
surjective map to a marked fibre imply characteristic divisibility on
that fibre, for all but finitely many complex slopes. -/
theorem fibreCentreLocalPencilDivisor (R B S : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra ℂ R] [Algebra R B] [Module.Finite R B] [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ S]
    (special : R →ₐ[ℂ] ℂ) (q : B →+* S) (sur : Function.Surjective q)
    (compat : ∀ r,q (algebraMap R B r)=algebraMap ℂ S (special r))
    (p : R) (live : special p≠0) (free : Module.Free (Localization.Away p) (LocalizedModule.Away p B))
    (z w : B) (gen : Algebra.adjoin R {z,w}=⊤) :
    ∃ bad : Set ℂ,bad.Finite ∧ ∀ l∉bad,let t := z+algebraMap ℂ R l • w
      ∀ F : Polynomial R,Polynomial.aeval t F=0 → (Algebra.lmul ℂ S (q t)).charpoly ∣ F.map special.toRingHom := by
  classical
  cases subsingleton_or_nontrivial S with
  | inl small =>
    refine ⟨∅,Set.finite_empty,?_⟩
    intro l _ t F _
    rw [Subsingleton.elim (Algebra.lmul ℂ S (q t)) 1,LinearMap.charpoly_one,Module.finrank_eq_zero_of_subsingleton,pow_zero]
    exact one_dvd _
  | inr nontrivialS =>
    let R' := Localization.Away p
    let B' := R' ⊗[R] B
    let j := algebraMap R R'
    let u : B →ₐ[R] B' := Algebra.TensorProduct.includeRight
    let sp : R' →+* ℂ := IsLocalization.Away.lift p (isUnit_iff_ne_zero.mpr live : IsUnit (special.toRingHom p))
    let _ : Algebra R ℂ := special.toRingHom.toAlgebra
    let _ : Algebra R' ℂ := sp.toAlgebra
    let _ : Algebra R S := ((algebraMap ℂ S).comp special.toRingHom).toAlgebra
    let _ : Algebra R' S := ((algebraMap ℂ S).comp sp).toAlgebra
    let _ : IsScalarTower R' ℂ S := IsScalarTower.of_algebraMap_eq' rfl
    have commute (r : R) : sp (j r)=special r := IsLocalization.Away.lift_eq _ _ _
    let _ : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq fun r => congrArg (algebraMap ℂ S) (commute r).symm
    let q₀ : B →ₐ[R] S := { toRingHom := q, commutes' := compat }
    let q' : B' →ₐ[R'] S := AlgHom.liftEquiv R R' B S q₀
    have qu (a : B) : q' (u a)=q a := (AlgHom.liftEquiv_tmul q₀ (1 : R') a).trans (one_smul _ _)
    have onto : Function.Surjective q' := fun s => by obtain ⟨a,rfl⟩ := sur s; exact ⟨u a,qu a⟩
    let _ : Nontrivial B' := q'.toRingHom.domain_nontrivial
    let _ : IsDomain B' := by
      let _ : Algebra B B' := Algebra.TensorProduct.rightAlgebra
      let T := Algebra.algebraMapSubmonoid B (Submonoid.powers p)
      apply IsLocalization.isDomain_of_le_nonZeroDivisors B' (M := T)
      apply le_nonZeroDivisors_of_noZeroDivisors
      intro zero
      have image := IsLocalization.map_units B' (⟨0,zero⟩ : T)
      change IsUnit ((algebraMap B B') 0) at image
      rw [map_zero] at image
      exact image.ne_zero rfl
    let _ : IsDomain R' := IsLocalization.Away.isDomain R' (show p≠0 from fun h => live (h ▸ map_zero special))
    let loc := LocalizedModule.mkLinearMap (Submonoid.powers p) B
    let _ : Module.Free R' B' := Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers p) R' loc).equiv.symm
    have generators : Algebra.adjoin R' {u z,u w}=⊤ := by
      change Algebra.adjoin R' {(1:R') ⊗ₜ[R] z,(1:R') ⊗ₜ[R] w}=⊤
      simpa only [Set.image_insert_eq,Set.image_singleton] using! Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R') {z,w} gen
    obtain ⟨bad,finite,divide⟩ := fibreCentreGenericPencilDivisor R' B' (u z) (u w) generators
    refine ⟨bad,finite,?_⟩
    intro l good t F ann
    have label : u t=u z+algebraMap ℂ R' l • u w := by
      dsimp only [t]
      rw [map_add,map_smul,←IsScalarTower.algebraMap_smul R' (algebraMap ℂ R l) (u w),←IsScalarTower.algebraMap_apply ℂ R R']
    have van : Polynomial.aeval (u t) (F.map j)=0 := by rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algHom_apply,ann,map_zero]
    have div := divide l good (F.map j) (label ▸ van)
    rw [←label] at div
    have out := fibreCentreQuotientDivisor q' onto (u t) (F.map j) div
    rw [qu,Polynomial.map_map] at out
    have ringmap : (algebraMap R' ℂ).comp j=special.toRingHom := RingHom.ext commute
    rwa [ringmap] at out

end
end SquareFreeQuintic
