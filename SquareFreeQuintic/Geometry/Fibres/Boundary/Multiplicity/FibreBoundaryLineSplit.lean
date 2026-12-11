/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupportSplit
import Mathlib.Tactic

/-! The two successive coordinate extensions over a line, with arbitrary complementary labels. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- At a line the two supported coordinates are adjoined in the order p, r.
The complementary labelling and the normalized pivot can be chosen arbitrarily. -/
theorem fibreBoundaryLineSplit (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℂ A]
    (p r : Fin 5) (pr : p≠r) (ι : Fin 3 ↪ Fin 5) (hp : p∉Set.range ι) (hr : r∉Set.range ι) (v : Fin 3) :
    let q := ι v
    let B := MvPolynomial (Fin 2) A
    let R := Localization.AtPrime (fibreBoundaryOppositePrime A (Fin 2))
    let U := fibreBoundarySupportLocalRing R
    let V := fibreBoundarySupportLocalRing U
    let k := Algebra.algHom ℂ R U
    let l := Algebra.algHom ℂ U V
    let b := v.insertNth (1:R) (fun j => algebraMap B R (X j))
    ∃ (Q : PrimeSpectrum (MvPolynomial (Fin 4) A)) (F : MvPolynomial (Fin 4) A →ₐ[ℂ] V),
      Q.asIdeal=(maximalIdeal A).map C ⊔ Ideal.span (X '' {i | q.succAbove i=p ∨ q.succAbove i=r}) ∧
      fibreBoundaryPresentsStalk F.toRingHom Q ∧ (∀ a : A,F (C a)=l (k (algebraMap A R a))) ∧
      F ∘ q.insertNth 1 X=Function.extend ι ((l.comp k) ∘ b)
        (fun i => if i=p then l (fibreBoundarySupportVariable R) else fibreBoundarySupportVariable U) := by
  classical
  intro q B R U V k l b
  let f := IsScalarTower.toAlgHom ℂ B R
  let live := v.succAboveEmb.trans ι
  have noP : p∉Set.range live := fun ⟨i,h⟩ => hp ⟨v.succAbove i,h⟩
  let inner := fibreBoundarySupportLabel p live noP
  let a := finSuccEquiv' (0 : Fin 3)
  let remaining := a.toEmbedding.trans inner
  have noR : r∉Set.range remaining := by
    rintro ⟨i,hi⟩
    change inner (a i)=r at hi
    cases e : a i with
    | none => rw [e] at hi; exact pr hi
    | some j => rw [e] at hi; exact hr ⟨v.succAbove j,hi⟩
  let lab := fibreBoundarySupportLabel r remaining noR
  obtain ⟨e,he⟩ := fibreBoundarySplitLabels q lab (by
    rintro (_|i)
    · exact fun h => hr ⟨v,h.symm⟩
    · change inner (a i)≠q
      cases ha : a i with
      | none => exact fun h => hp ⟨v,h.symm⟩
      | some j => exact ι.injective.ne (v.succAbove_ne j))
  let P : PrimeSpectrum B := ⟨fibreBoundaryOppositePrime A (Fin 2),inferInstance⟩
  obtain ⟨old,loc⟩ := fibreBoundarySplitRatioStalk A 2
  let s := {i : Fin 3 | (a i).elim True (·∈(∅ : Set (Fin 2)))}
  obtain ⟨P₁,c₁,h₁⟩ := fibreBoundarySplitStalk a f P ∅ old loc
  let G := fibreBoundarySplitMap a f
  obtain ⟨Q,c₂,h₂⟩ := fibreBoundarySplitStalk e G P₁ s c₁ h₁
  let F := fibreBoundarySplitMap e G
  obtain ⟨base₁,vars₁⟩ := fibreBoundarySplitCoordinates a f
  obtain ⟨base₂,vars₂⟩ := fibreBoundarySplitCoordinates e G
  have support : {i | (e i).elim True (·∈s)}={i | q.succAbove i=p ∨ q.succAbove i=r} := by
    ext i
    change (e i).elim True (·∈s) ↔ q.succAbove i=p ∨ q.succAbove i=r
    rw [he i]
    cases h : e i with
    | none => simp [lab,fibreBoundarySupportLabel]
    | some j =>
      change j∈s ↔ inner (a j)=p ∨ inner (a j)=r
      cases ha : a j with
      | none => simp [s,ha,inner,fibreBoundarySupportLabel]
      | some w =>
        have ne₁ : ι (v.succAbove w)≠p := fun h => hp ⟨_,h⟩
        have ne₂ : ι (v.succAbove w)≠r := fun h => hr ⟨_,h⟩
        simp [s,ha,inner,fibreBoundarySupportLabel,live,ne₁,ne₂]
  let y (i : Fin 5) := if i=p then l (fibreBoundarySupportVariable R) else fibreBoundarySupportVariable U
  refine ⟨Q,F,c₂.trans (by rw [support]),h₂,fun t => ?_,?_⟩
  · exact (base₂ t).trans (congrArg l ((base₁ t).trans (congrArg k (IsScalarTower.algebraMap_apply A B R t).symm)))
  · apply fibreBoundarySplitTuple F q
    · change Function.extend ι ((l.comp k) ∘ b) y (ι v)=1
      rw [ι.injective.extend_apply]
      change (l.comp k) (b v)=1
      rw [show b v=1 from Fin.insertNth_apply_same ..,map_one]
    · intro i
      rw [vars₂ i,he i]
      cases h : e i with
      | none =>
        change fibreBoundarySupportVariable U=Function.extend ι ((l.comp k) ∘ b) y r
        rw [Function.extend_apply' _ _ _ hr]
        simp [y,pr.symm]
      | some j =>
        change l (G (X j))=Function.extend ι ((l.comp k) ∘ b) y (inner (a j))
        rw [vars₁ j]
        cases ha : a j with
        | none =>
          change l (fibreBoundarySupportVariable R)=Function.extend ι ((l.comp k) ∘ b) y p
          rw [Function.extend_apply' _ _ _ hp]
          simp [y]
        | some w =>
          change l (k (f (X w)))=Function.extend ι ((l.comp k) ∘ b) y (ι (v.succAbove w))
          rw [ι.injective.extend_apply]
          change l (k (f (X w)))=l (k (b (v.succAbove w)))
          rw [show b (v.succAbove w)=f (X w) from Fin.insertNth_apply_succAbove ..]
end
end SquareFreeQuintic
