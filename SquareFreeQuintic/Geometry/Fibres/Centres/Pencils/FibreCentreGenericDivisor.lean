/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreEliminantSpecialization
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic

/-! A two-generated finite free chart of an integral surface supplies its
characteristic divisor directly from an annihilating Chow equation. -/

@[expose] public section
namespace SquareFreeQuintic
open Algebra
open scoped TensorProduct
noncomputable section

/-- Outside finitely many constant slopes, every annihilating equation on
a two-generated finite free integral chart is divisible by the characteristic
polynomial of multiplication by the label. The divisor lives over the chart
itself, so it can be specialized to a fibre with coincident points. -/
theorem fibreCentreGenericPencilDivisor (R B : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra ℂ R] [Algebra R B] [Module.Finite R B] [Module.Free R B]
    (z w : B) (gen : Algebra.adjoin R {z,w}=⊤) :
    ∃ bad : Set ℂ,bad.Finite ∧ ∀ l∉bad,let t := z+algebraMap ℂ R l • w
      ∀ F : Polynomial R,Polynomial.aeval t F=0 → (Algebra.lmul R B t).charpoly ∣ F := by
  classical
  let K := FractionRing R
  let E := K ⊗[R] B
  let q : B →ₐ[R] E := Algebra.TensorProduct.includeRight
  have domain : IsDomain E := by
    let _ : Algebra B E := Algebra.TensorProduct.rightAlgebra
    apply IsLocalization.isDomain_of_le_nonZeroDivisors E (M := Algebra.algebraMapSubmonoid B (nonZeroDivisors R))
    exact map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R B) le_rfl
  have generate : Algebra.adjoin K {q z,q w}=⊤ := by
    change Algebra.adjoin K {(1:K) ⊗ₜ[R] z,(1:K) ⊗ₜ[R] w}=⊤
    simpa only [Set.image_insert_eq,Set.image_singleton] using!
      Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) {z,w} gen
  let _ : Field E := (isField_of_isIntegral_of_isField' (S := E) (Field.toIsField K)).toField
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  obtain ⟨bad,finite,primitive⟩ := fibreCentrePrimitiveSlopes K E (q z) (q w) generate
  refine ⟨bad,finite,?_⟩
  intro l good t F zero
  have eqn : q t=q z+(algebraMap ℂ K l) • q w := by
    dsimp only [t]
    rw [map_add,map_smul,←IsScalarTower.algebraMap_smul K (algebraMap ℂ R l) (q w),←IsScalarTower.algebraMap_apply ℂ R K]
  have prim := primitive l good
  rw [←eqn] at prim
  have van : Polynomial.aeval (q t) (F.map (algebraMap R K))=0 := by
    rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algHom_apply,zero,map_zero]
  let g := Algebra.lmul K E (q t)
  have dim := (Field.primitive_element_iff_minpoly_natDegree_eq K (q t)).mp prim
  have ident : g.charpoly=minpoly K (q t) := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite K _)) g.charpoly_monic
    (minpoly.dvd K _ (Algebra.aeval_self_charpoly_lmul (R := K) _)) (by rw [LinearMap.charpoly_natDegree,dim])
  apply (Polynomial.map_dvd_map (algebraMap R K) (IsFractionRing.injective R K) (LinearMap.charpoly_monic _)).mp
  rw [←LinearMap.charpoly_baseChange,Algebra.baseChange_lmul]
  change g.charpoly ∣ F.map _
  rw [ident]
  exact minpoly.dvd K _ van

end
end SquareFreeQuintic
