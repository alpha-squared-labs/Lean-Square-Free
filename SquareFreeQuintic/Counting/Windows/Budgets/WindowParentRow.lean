/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowCertificate
public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowConjugateEquations

/-! The rows used at a parent of the window tree. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- A low-window parameter or one of the nine middle-window rows. -/
inductive LowMiddleWindowRow
  | low
  | middle (i : Fin 9)

/-- The actual closed range on which the row applies. -/
def windowParentRowContains (row : LowMiddleWindowRow) (η : ℝ) : Prop :=
  match row with
  | .low => η ∈ Set.Icc (1:ℝ) 1.2501
  | .middle i => η ∈ Set.Icc (middleWindowRows i).lo (middleWindowRows i).hi

/-- The local threshold from the budget at the indicated dimension. -/
def windowParentRowExponents (row : LowMiddleWindowRow) (η j : ℝ) : Fin 5 → ℝ :=
  match row with
  | .low => lowWindowLayerExponents η j
  | .middle i => middleWindowLayerExponents (middleWindowRows i) η j

theorem middleWindowRowSide (i : Fin 9) {η : ℝ} (mem : windowParentRowContains (.middle i) η) :
    η ∈ (if (middleWindowRows i).upper then Set.Icc (1.33:ℝ) 1.485 else Set.Icc (1.2501:ℝ) 1.33) := by
  rcases mem with ⟨lo,hi⟩
  fin_cases i <;> norm_num [middleWindowRows] at lo hi ⊢ <;> exact ⟨by linarith,by linarith⟩

theorem lowMiddleWindowRowRange (row : LowMiddleWindowRow) {η : ℝ} (mem : windowParentRowContains row η) : η ∈ Set.Icc (1:ℝ) 1.485 := by
  cases row with
  | low => exact ⟨mem.1,mem.2.trans (by norm_num)⟩
  | middle i =>
    have h := middleWindowRowSide i mem
    split at h <;> exact ⟨(by norm_num : (1:ℝ) ≤ _).trans h.1,h.2.trans (by norm_num)⟩

/-- The constant terms in the three-dimensional prime budgets.
The middle-window rows share one bound on each side of 1.33. -/
theorem windowParentThreefoldLowerBound (row : LowMiddleWindowRow) (η j : ℝ) :
    (match row with
      | .low => 0.06825
      | .middle k => if (middleWindowRows k).upper then 0.0652 else 0.06725) ≤
      windowParentRowExponents row η j 2 := by
  cases row with
  | low => exact (le_max_left .. : 0.06825 ≤ lowThreefoldExponent η)
  | middle k =>
    change (if (middleWindowRows k).upper then 0.0652 else 0.06725) ≤ middleThreefoldExponent (middleWindowRows k).upper η
    cases (middleWindowRows k).upper
    · simp only [middleThreefoldExponent,Bool.false_eq_true,ite_false]
      exact le_max_left ..
    · simp only [middleThreefoldExponent,ite_true]
      exact (le_max_left ..).trans (le_max_left ..)

/-- Put the first selected ratio coordinate on the analytic axis. Both
the saturated equation and the degree of the paired field are retained. -/
theorem pairedSectionAtAxisZero {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    {h l s : ℕ} (I : Fin (h+1) ↪ Fin 5) (P : BiPoly (h+1)) (eqn : sectionEquation D I P l s) :
    ∃ (J : Fin (h+1) ↪ Fin 5) (Q : BiPoly (h+1)), J 0 = 0 ∧ sectionEquation D J Q l s ∧
      Module.finrank (pairedField D J) F = Module.finrank (pairedField D I) F := by
  obtain ⟨σ,π,τ,atAxis,hc,_,h⟩ := branchRootTransport D (I 0) 0
  refine ⟨I.trans π.toEmbedding,conjugateBiSection σ.toRingEquiv (Equiv.refl _) P,atAxis,?_,?_⟩
  · simpa using conjugateSectionEquation D I P eqn π (Equiv.refl _) σ τ hc
      (fun k => (h k).1) (fun k => (h k).2.1) (fun k => (h k).2.2)
  · exact (pairedFieldConjugateDegree D I π σ τ hc (fun k => (h k).2.1) (fun k => (h k).2.2)).symm

end
end SquareFreeQuintic
