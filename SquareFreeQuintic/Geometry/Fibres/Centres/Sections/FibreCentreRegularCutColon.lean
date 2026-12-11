/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import Mathlib.Tactic

/-! Successive regular cuts of the colon exact sequence used for generic lengths. -/

@[expose] public section
namespace SquareFreeQuintic
variable {R : Type*} [CommRing R]

/-- Add cutting equations successively in the original coordinate ring. -/
def fibreCentreCutIdeal (I : Ideal R) (cuts : List R) : Ideal R :=
  cuts.foldl (fun J x => J ⊔ Ideal.span {x}) I

private theorem cutCons (P : Ideal R) (x : R) (xs : List R) :
    fibreCentreCutIdeal P (x::xs)=fibreCentreCutIdeal (P⊔Ideal.span {x}) xs := rfl

/-- Each successive equation acts injectively on the preceding quotient.
A unit equation, which gives an empty intersection, is allowed. -/
def fibreCentreCutsRegular (I : Ideal R) : List R → Prop
  | [] => True
  | x :: xs => I.colon {x}=I ∧ fibreCentreCutsRegular (I ⊔ Ideal.span {x}) xs

/-- Cutting the colon exact sequence by a regular element on its right
quotient preserves its left term as an actual colon ideal. -/
theorem fibreCentreRegularCutColon (I : Ideal R) (f x : R)
    (reg : (I ⊔ Ideal.span {f}).colon {x}=I ⊔ Ideal.span {f}) :
    (I ⊔ Ideal.span {x}).colon {f}=I.colon {f} ⊔ Ideal.span {x} := by
  let J := I ⊔ Ideal.span {f}
  apply le_antisymm
  · intro a ha
    obtain ⟨t,p,hp,eqn⟩ := Ideal.mem_span_singleton_sup.mp (sup_comm I (Ideal.span {x}) ▸ Submodule.mem_colon_singleton.mp ha)
    have tx : t*x∈J := by
      rw [←add_sub_cancel_right (t*x) p,eqn]
      exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a,mul_comm ..⟩)) (Ideal.mem_sup_left hp)
    have tj : t∈I⊔Ideal.span {f} := by
      rw [←reg]; exact Submodule.mem_colon_singleton.mpr tx
    obtain ⟨b,s,hs,rep⟩ := Ideal.mem_span_singleton_sup.mp (sup_comm I (Ideal.span {f}) ▸ tj)
    have mem : (a-b*x)*f∈I := by
      have id : (a-b*x)*f=s*x+p := by rw [←rep] at eqn; linear_combination -eqn
      rw [id]; exact I.add_mem (I.mul_mem_right _ hs) hp
    exact (sub_add_cancel a (b*x)) ▸ Ideal.add_mem _ (Ideal.mem_sup_left (Submodule.mem_colon_singleton.mpr mem))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨b,mul_comm ..⟩))
  · apply sup_le
    · intro a ha
      exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left (Submodule.mem_colon_singleton.mp ha))
    · exact le_sup_right.trans Ideal.le_colon

/-- Adding an arbitrary ideal commutes with a finite list of cuts. -/
theorem fibreCentreCutIdealSup (I K : Ideal R) (xs : List R) :
    fibreCentreCutIdeal (I⊔K) xs=fibreCentreCutIdeal I xs⊔K := by
  induction xs generalizing I with
  | nil => rfl
  | cons x xs ih =>
    change fibreCentreCutIdeal ((I⊔K)⊔Ideal.span {x}) xs=_
    rw [sup_right_comm,ih]; rfl

/-- The localized lengths in a colon split remain additive after the
whole sequence whenever the equations are regular on its right quotient. -/
theorem fibreCentreCutLocalLength (I : Ideal R) (f : R) (xs : List R)
    (reg : fibreCentreCutsRegular (I⊔Ideal.span {f}) xs) (p : PrimeSpectrum R) :
    coneLocalQuotientLength (fibreCentreCutIdeal I xs) p =
      coneLocalQuotientLength (fibreCentreCutIdeal (I⊔Ideal.span {f}) xs) p +
      coneLocalQuotientLength (fibreCentreCutIdeal (I.colon {f}) xs) p := by
  have colon : (fibreCentreCutIdeal I xs).colon {f}=fibreCentreCutIdeal (I.colon {f}) xs := by
    induction xs generalizing I with
    | nil => rfl
    | cons x xs ih =>
      change (fibreCentreCutIdeal (I⊔Ideal.span {x}) xs).colon {f}=fibreCentreCutIdeal (I.colon {f}⊔Ideal.span {x}) xs
      rw [←fibreCentreRegularCutColon I f x reg.1]
      exact ih _ (by simpa only [sup_right_comm I (Ideal.span {f})] using reg.2)
  rw [localLengthCut (fibreCentreCutIdeal I xs) f p,colon,fibreCentreCutIdealSup]

end SquareFreeQuintic
