/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportSplit
import Mathlib.Tactic

/-! The four-variable chart and the one-support-variable chart over a coordinate vertex. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- At a vertex the chart prime is the one-variable extension of the generic
ratio stalk. The homomorphism matches both the coefficients and the five
opposite coordinates, including the normalized pivot. -/
theorem fibreBoundaryVertexSplit (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (p : Fin 5) (v : Fin 4) :
    let q := p.succAbove v
    let B := MvPolynomial (Fin 3) A
    let R := Localization.AtPrime (fibreBoundaryOppositePrime A (Fin 3))
    let U := fibreBoundarySupportLocalRing R
    let k := Algebra.algHom ℂ R U
    let b := v.insertNth (1:R) (fun j => algebraMap B R (X j))
    ∃ (Q : PrimeSpectrum (MvPolynomial (Fin 4) A)) (F : MvPolynomial (Fin 4) A →ₐ[ℂ] U),
      Q.asIdeal=(maximalIdeal A).map C ⊔ Ideal.span (X '' {i | q.succAbove i=p}) ∧
      fibreBoundaryPresentsStalk F.toRingHom Q ∧
      (∀ a : A,F (C a)=k (algebraMap A R a)) ∧
      F ∘ q.insertNth 1 X=Function.extend p.succAbove (k ∘ b) (fun _ => fibreBoundarySupportVariable R) := by
  classical
  intro q B R U k b
  let f := IsScalarTower.toAlgHom ℂ B R
  let live := v.succAboveEmb.trans p.succAboveEmb
  have off : p∉Set.range live := fun ⟨i,hi⟩ => p.succAbove_ne _ hi
  let lab := fibreBoundarySupportLabel p live off
  obtain ⟨e,he⟩ := fibreBoundarySplitLabels q lab (by
    rintro (_|j)
    · exact (p.succAbove_ne v).symm
    · exact p.succAbove_right_injective.ne (v.succAbove_ne j))
  let P : PrimeSpectrum B := ⟨fibreBoundaryOppositePrime A (Fin 3),inferInstance⟩
  obtain ⟨old,loc⟩ := fibreBoundarySplitRatioStalk A 3
  obtain ⟨Q,centre,pres⟩ := fibreBoundarySplitStalk e f P ∅ old loc
  let F := fibreBoundarySplitMap e f
  obtain ⟨base,vars⟩ := fibreBoundarySplitCoordinates e f
  have support : {i | (e i).elim True (·∈(∅ : Set (Fin 3)))}={i | q.succAbove i=p} := by
    ext i
    change (e i).elim True (·∈(∅ : Set (Fin 3))) ↔ q.succAbove i=p
    rw [he i]
    cases h : e i with
    | none => simp [lab,fibreBoundarySupportLabel]
    | some j => simp [lab,fibreBoundarySupportLabel,live,Fin.succAbove_ne]
  refine ⟨Q,F,centre.trans (by rw [support]),pres,fun a => (base a).trans ?_,?_⟩
  · exact congrArg k (IsScalarTower.algebraMap_apply A B R a).symm
  · apply fibreBoundarySplitTuple F q
    · rw [show q=p.succAbove v from rfl,p.succAbove_right_injective.extend_apply]
      change k (b v)=1
      rw [show b v=1 from Fin.insertNth_apply_same ..,map_one]
    · intro i
      rw [vars i,he i]
      cases h : e i with
      | none =>
        change fibreBoundarySupportVariable R=Function.extend p.succAbove (k ∘ b) (fun _ => fibreBoundarySupportVariable R) p
        exact (Function.extend_apply' (f := p.succAbove) (k ∘ b) (fun _ => fibreBoundarySupportVariable R) p
          (fun ⟨j,hj⟩ => p.succAbove_ne j hj)).symm
      | some j =>
        change k (f (X j))=Function.extend p.succAbove (k ∘ b) _ (p.succAbove (v.succAbove j))
        rw [p.succAbove_right_injective.extend_apply]
        change k (f (X j))=k (b (v.succAbove j))
        rw [show b (v.succAbove j)=f (X j) from Fin.insertNth_apply_succAbove ..]
end
end SquareFreeQuintic
