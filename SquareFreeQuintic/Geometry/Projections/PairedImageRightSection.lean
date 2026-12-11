/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import Mathlib.Tactic

/-! The right hyperplane degree on the actual paired image. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private theorem coneBoxShiftRight (h a b : ℕ) (hb : 0<b) (x y : ℕ) :
    coneBoxCount h a (b-1) x y = coneBoxCount h a b x (1+y) := by
  have size : (x≤a ∧ y≤b-1) ↔ (x≤a ∧ 1+y≤b) := by omega
  have shift : b-1-y = b-(1+y) := by omega
  simp only [coneBoxCount,size,shift]

private theorem coneCutsShiftRight (h a b : ℕ) (hb : 0<b) (cuts : List (ℕ×ℕ)) (x y : ℕ) :
    coneCutDifference (coneBoxCount h a (b-1)) cuts x y =
      coneCutDifference (coneBoxCount h a b) cuts x (1+y) := by
  induction cuts generalizing x y with
  | nil => exact coneBoxShiftRight h a b hb x y
  | cons uv cuts ih =>
    obtain ⟨u,v⟩ := uv
    simp only [coneCutDifference,ih,add_assoc]

private theorem pairedRightDifference (l s a b : ℕ) (ha : l+2≤a) (hb : s+2≤b) :
    coneCutDifference (coneBoxCount 2 a b) [(0,1),(2,1),(l,s)] 0 0 =
      ((l:ℝ)+2*s)*a + 2*l*b + (3*l-(l:ℝ)^2)/2 + (s:ℝ)*(1-2*l) := by
  have box (x y : ℕ) (hx : x≤a) (hy : y≤b) :
      coneBoxCount 2 a b x y =
        ((a:ℝ)-x+2)*((a:ℝ)-x+1)*((b:ℝ)-y+2)*((b:ℝ)-y+1)/4 := by
    simp only [coneBoxCount,hx,hy,true_and,ite_true,Nat.cast_choose_two,Nat.cast_add,Nat.cast_sub hx,
      Nat.cast_sub hy,Nat.cast_ofNat]
    ring
  simp only [coneCutDifference,zero_add]
  rw [box 0 0 (by omega) (by omega),box l s (by omega) (by omega),
    box 2 1 (by omega) (by omega),box (2+l) (1+s) (by omega) (by omega),
    box 0 1 (by omega) (by omega),box l (1+s) (by omega) (by omega),
    box 2 2 (by omega) (by omega),box (2+l) (2+s) (by omega) (by omega)]
  push_cast
  ring

/-- For any nonzero right hyperplane section on the actual paired image
of bidegree `(l,s)`, its left Hilbert coefficient is `l+2s` and its
right coefficient is `2l`. -/
theorem pairedImageRightSectionLinear {K : Type*} [Field K] [Algebra ℂ K]
    (D : Branch K) (I : Fin 3 ↪ Fin 5) {P : BiPoly 3} {l s : ℕ} (row : sectionEquation D I P l s)
    (g : BiPoly 3) (hg : g ∈ coneDegreeSpace 3 (0,1)) (live : g ∉ imageIdeal D I) :
    coneLinearHilbert (imageIdeal D I ⊔ Ideal.span {g}) (l+2*s) (2*l) := by
  apply coneLinearHilbertOfNat
  refine ⟨max (l+2) (s+2),(3*l-(l:ℝ)^2)/2 + (s:ℝ)*(1-2*l),fun a b ha hb => ?_⟩
  have hl : l+2≤a := ((le_max_left _ _).trans ha.le)
  have hs : s+2≤b := ((le_max_right _ _).trans hb.le)
  have bp : 0<b := by omega
  have cut := conePieceCut (imageIdeal D I) (RingHom.ker_isPrime _)
    (coneScaleKernelHomogeneous (D.a ∘ I) (D.b ∘ I)) hg live ((a:ℤ),(b:ℤ))
  rw [Prod.mk_sub_mk,sub_zero,show (b:ℤ)-1 = ((b-1 : ℕ):ℤ) by omega] at cut
  rw [cut,branchConePieceDimension,branchConePieceDimension,
    pairedHilbertFunction D 2 l s (Or.inl rfl) I P row,pairedHilbertFunction D 2 l s (Or.inl rfl) I P row,
    coneCutsShiftRight _ _ _ bp]
  have formula := pairedRightDifference l s a b hl hs
  simp only [pairedCuts,show 2-1=1 from rfl,List.replicate_succ,List.replicate_zero,List.nil_append,
    List.cons_append,coneCutDifference,zero_add,add_zero] at formula ⊢
  push_cast
  linarith only [formula]

end
end SquareFreeQuintic
