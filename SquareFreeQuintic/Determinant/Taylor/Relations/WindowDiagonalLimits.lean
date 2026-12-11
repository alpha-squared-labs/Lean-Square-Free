/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowDiagonalContact

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Metric
noncomputable section
open scoped Classical

private theorem diagonalTerm {h : ℕ} (i : Fin h) (c : ℂ) :
    C c*X (.inl i)*X (.inr i) = monomial (bilinearMonomial (i,i)) c := by
  simp [X,C_mul_monomial,bilinearMonomial,add_comm]

/-- Diagonality in the original biform coordinates is a closed support
condition on its coefficients. -/
def diagonalWindowSupport {h : ℕ} (P : BiPoly h) : Prop :=
  ∀ m ∈ P.support, ∃ i : Fin h, m = bilinearMonomial (i,i)

theorem diagonalWindowSupportOfSum {h : ℕ} (c : Fin h → ℂ) :
    diagonalWindowSupport (∑ i, C (c i)*X (.inl i)*X (.inr i)) := by
  intro m hm
  by_contra! bad
  apply mem_support_iff.mp hm
  simp only [diagonalTerm,coeff_sum,coeff_monomial]
  exact sum_eq_zero (fun i _ => by simp [(bad i).symm])

private theorem diagonalExpansion {h : ℕ} (P : BiPoly h) (diagonal : diagonalWindowSupport P) :
    P = ∑ i, C (P.coeff (bilinearMonomial (i,i)))*X (.inl i)*X (.inr i) := by
  have inj : Function.Injective (fun i : Fin h => bilinearMonomial (i,i)) := by
    intro i j eqn
    by_contra ne
    have atj := DFunLike.congr_fun eqn (.inr i)
    simp [bilinearMonomial,ne] at atj
  simp_rw [diagonalTerm]
  ext m
  simp only [coeff_sum,coeff_monomial]
  by_cases idx : ∃ i, m = bilinearMonomial (i,i)
  · obtain ⟨i,rfl⟩ := idx
    simp [inj.eq_iff]
  · have zero := notMem_support_iff.mp (fun hm => idx (diagonal m hm))
    have miss (i : Fin h) : bilinearMonomial (i,i) ≠ m := fun eqn => idx ⟨i,eqn.symm⟩
    simp [zero,miss]

/-- At any fixed parameter with a nonzero diagonal equation and nonzero
center coordinates, the specialized cleared relation has a spatial term
of order at most one. -/
theorem diagonalWindowSpecialization {r : ℕ} (roots : Fin (r+1) → ℂ)
    (p : windowEquationParameters r 1 1 → ℂ)
    (nz : map (eval p) (windowEquationFamily r 1 1) ≠ 0)
    (diag : diagonalWindowSupport (map (eval p) (windowEquationFamily r 1 1)))
    (units : ∀ i : Fin r, p (.inl (some i)) ≠ 0) :
    let Q := map (eval p) (windowClearedEquation 1 1 roots)
    Q.coeff 0 ≠ 0 ∨ ∃ i : Fin r, Q.coeff (Finsupp.single (some i) 1) ≠ 0 := by
  let P := map (eval p) (windowEquationFamily r 1 1)
  let c (i : Fin (r+1)) := P.coeff (bilinearMonomial (i,i))
  have eqn : P = ∑ i, C (c i)*X (.inl i)*X (.inr i) := diagonalExpansion _ diag
  have cn : c ≠ 0 := by intro bad; apply nz; simpa [bad] using eqn
  have first := diagonalWindowFirstJet roots c (fun i => p (.inl (some i))) (p (.inl none)) cn units
  dsimp only
  rw [windowClearedEquation,pairedTaylorSpecialization]
  change _ ∨ _
  rw [show map (eval p) (windowEquationFamily r 1 1) = _ from eqn]
  simpa only [map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',Sum.elim_inl,Sum.elim_inr,eval_X,mul_assoc] using first

/-- The sharp bound D = w on the entire set of coefficientwise limits for
moving diagonal (1,1) equations. The scale may tend to zero, the coefficients
may vary without an initial bound, and each center coordinate stays in a
fixed annulus. -/
theorem diagonalWindowLimitOrder {r : ℕ} (roots : Fin (r+1) → ℂ) (w ξ H δ : ℝ)
    (hw : 0 ≤ w) (hH : 1 ≤ H) (hd : 0 < δ) (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ)))
    (data : ∀ v ∈ V, bidegree v.1 1 1 ∧ v.1 ≠ 0 ∧ diagonalWindowSupport v.1 ∧
      ‖v.2.1‖ ≤ H ∧ ∀ i, δ ≤ ‖v.2.2 i‖ ∧ ‖v.2.2 i‖ ≤ H) :
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    ∀ z ∈ pairedRelationLimits (windowClearedEquation 1 1 roots) (realizedWindowParameters 1 1 V),
      ∃ m, Finsupp.weight weights m ≤ w ∧ z m ≠ 0 := by
  intro weights
  let S := realizedWindowParameters 1 1 V
  let B := windowEquationFamily r 1 1
  let F := windowClearedEquation 1 1 roots
  let T := windowEquationSupport (r+1) 1 1
  have enc (v) (hv : v ∈ V) := windowEquationEncoding v.1 (data v hv).1 (data v hv).2.1 v.2.1 v.2.2 H
    hH (data v hv).2.2.2.1 (fun i => ((data v hv).2.2.2.2 i).2)
  have bounded : S ⊆ closedBall 0 H := by rintro _ ⟨v,hv,rfl⟩; exact (enc v hv).1
  have compact := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal bounded isClosed_closedBall)
  have normsum (p) (hp : p ∈ closure S) : ∑ i : ↥T, ‖p (.inr i)‖ = 1 := by
    have cont : Continuous (fun q : windowEquationParameters r 1 1 → ℂ => ∑ i : ↥T, ‖q (.inr i)‖) := by fun_prop
    apply closure_minimal (t := {q | ∑ i : ↥T, ‖q (.inr i)‖ = 1}) _ (isClosed_eq cont continuous_const) hp
    rintro _ ⟨v,hv,rfl⟩
    change ∑ m : ↥T, ‖normalizedTaylorCoefficients v.1 m.val‖ = 1
    rw [Finset.sum_coe_sort T (fun m => ‖normalizedTaylorCoefficients v.1 m‖)]
    exact normalizedTaylorNormSum (data v hv).2.1 (fun m hm => (memWindowEquationSupport m).mpr ((data v hv).1 m hm))
  have special (p) (hp : p ∈ closure S) : (map (eval p) F).coeff 0 ≠ 0 ∨
      ∃ i : Fin r, (map (eval p) F).coeff (Finsupp.single (some i) 1) ≠ 0 := by
    apply diagonalWindowSpecialization
    · intro zero
      have all (m : ↥T) : p (.inr m) = 0 := by
        have eqn := congrArg (fun Q : BiPoly (r+1) => Q.coeff m.val) zero
        simpa [windowEquationFamilyCoeff,m.property] using eqn
      have mass := normsum p hp
      simp [all] at mass
    · intro m hm
      by_contra bad
      have cont := (B.coeff m).continuous_eval
      have van : eval p (B.coeff m) = 0 := by
        apply closure_minimal (t := {q | eval q (B.coeff m) = 0}) _ (isClosed_eq cont continuous_const) hp
        rintro _ ⟨v,hv,rfl⟩
        obtain ⟨c,_,eqn⟩ := (enc v hv).2
        change eval _ (B.coeff m) = 0
        rw [← coeff_map]
        change (map _ (windowEquationFamily r 1 1)).coeff m = 0
        rw [eqn,coeff_C_mul,notMem_support_iff.mp (fun h => bad ((data v hv).2.2.1 m h)),mul_zero]
      exact mem_support_iff.mp hm ((coeff_map ..).trans van)
    · intro i
      have low : δ ≤ ‖p (.inl (some i))‖ := by
        apply closure_minimal (t := {q | δ ≤ ‖q (.inl (some i))‖}) _
          (isClosed_le continuous_const (show Continuous (fun q : windowEquationParameters r 1 1 → ℂ => ‖q (.inl (some i))‖) by fun_prop)) hp
        rintro _ ⟨v,hv,rfl⟩
        exact ((data v hv).2.2.2.2 i).1
      exact norm_pos_iff.mp (hd.trans_le low)
  have nz (p) (hp : p ∈ closure S) : map (eval p) F ≠ 0 := by
    intro zero
    rcases special p hp with c | ⟨i,c⟩ <;> simp [zero] at c
  intro z hz
  obtain ⟨p,hp,rfl⟩ := compactWindowRelationLimits F (closure S) compact nz z ((pairedRelationLimitsClosure F S).symm ▸ hz)
  have get (m) (nonzero : (map (eval p) F).coeff m ≠ 0) :
      normalizedTaylorCoefficients (map (eval p) F) m ≠ 0 := by
    unfold normalizedTaylorCoefficients
    apply div_ne_zero nonzero
    exact_mod_cast ((norm_pos_iff.mpr nonzero).trans_le
      (single_le_sum (f := fun k => ‖(map (eval p) F).coeff k‖) (fun _ _ => norm_nonneg _) (mem_support_iff.mpr nonzero))).ne'
  rcases special p hp with c | ⟨i,c⟩
  · exact ⟨0,by simpa using hw,get _ c⟩
  · exact ⟨_,by simp [weights,Finsupp.weight_single],get _ c⟩

end
end SquareFreeQuintic
