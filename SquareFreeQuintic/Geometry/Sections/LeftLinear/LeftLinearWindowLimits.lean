/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.LeftLinearWindowJet

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Metric
open scoped Classical Topology
noncomputable section

/-- A low term at each limit of the realized equation parameters gives
the same bound on the full normalized relation closure.
The time scale may vanish in that closure. -/
theorem windowRegularLimitOrderOnClosure {r l s : ℕ} (roots : Fin (r+1) → ℂ) (weights : Option (Fin r) → ℝ)
    (D H δ : ℝ) (one : 1 ≤ H) (positive : 0 < δ)
    (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))) (data : ∀ v ∈ V,
      bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ j, δ ≤ ‖v.2.2 j‖ ∧ ‖v.2.2 j‖ ≤ H)
    (jet : ∀ p : windowEquationParameters r l s → ℂ, p ∈ closure (realizedWindowParameters l s V) →
      map (eval p) (windowEquationFamily r l s) ≠ 0 →
      (∀ j : Fin r, p (.inl (some j)) ≠ 0) →
      ∃ m, Finsupp.weight weights m ≤ D ∧ (map (eval p) (windowClearedEquation l s roots)).coeff m ≠ 0) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation l s roots) (realizedWindowParameters l s V),
      ∃ m, Finsupp.weight weights m ≤ D ∧ v m ≠ 0 := by
  let S := realizedWindowParameters l s V
  let F := windowClearedEquation l s roots
  let T := windowEquationSupport (r+1) l s
  have bounded : S ⊆ closedBall 0 H := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨degree,nz,sc,ct⟩ := data v hv
    exact (windowEquationEncoding v.1 degree nz v.2.1 v.2.2 H one sc (fun i => (ct i).2)).1
  have compact := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal bounded isClosed_closedBall)
  have nonzero (p) (hp : p ∈ closure S) : map (eval p) (windowEquationFamily r l s) ≠ 0 := by
    have cont : Continuous (fun q : windowEquationParameters r l s → ℂ => ∑ i : ↥T, ‖q (.inr i)‖) := by fun_prop
    have mass : ∑ i : ↥T, ‖p (.inr i)‖ = 1 := by
      apply closure_minimal (t := {q | ∑ i : ↥T, ‖q (.inr i)‖ = 1}) _ (isClosed_eq cont continuous_const) hp
      rintro _ ⟨v,hv,rfl⟩
      change ∑ i : ↥T, ‖normalizedTaylorCoefficients v.1 i.val‖ = 1
      rw [sum_coe_sort T (fun m => ‖normalizedTaylorCoefficients v.1 m‖)]
      exact normalizedTaylorNormSum (data v hv).2.1 (fun m hm => (memWindowEquationSupport m).mpr ((data v hv).1 m hm))
    intro zero
    have coords (m : ↥T) : p (.inr m) = 0 := by
      have eqn := congrArg (fun Q : BiPoly (r+1) => Q.coeff m.val) zero
      simpa [windowEquationFamilyCoeff,m.property] using eqn
    simp [coords] at mass
  have units (p) (hp : p ∈ closure S) (j : Fin r) : p (.inl (some j)) ≠ 0 := by
    have low : δ ≤ ‖p (.inl (some j))‖ := by
      apply closure_minimal (t := {q | δ ≤ ‖q (.inl (some j))‖}) _
        (isClosed_le continuous_const (show Continuous (fun q : windowEquationParameters r l s → ℂ => ‖q (.inl (some j))‖) by fun_prop)) hp
      rintro _ ⟨v,hv,rfl⟩; exact ((data v hv).2.2.2 j).1
    exact norm_pos_iff.mp (positive.trans_le low)
  have regular (p) (hp : p ∈ closure S) : map (eval p) F ≠ 0 := by
    obtain ⟨m,_,ne⟩ := jet p hp (nonzero p hp) (units p hp)
    exact fun h => ne (by change (map (eval p) F).coeff m = 0; simp [h])
  intro v hv
  obtain ⟨p,hp,rfl⟩ := compactWindowRelationLimits F (closure S) compact regular v ((pairedRelationLimitsClosure F S).symm ▸ hv)
  obtain ⟨m,wt,nz⟩ := jet p hp (nonzero p hp) (units p hp)
  refine ⟨m,wt,div_ne_zero nz ?_⟩
  exact_mod_cast ((norm_pos_iff.mpr nz).trans_le (single_le_sum (f := fun j => ‖(map (eval p) F).coeff j‖)
    (fun _ _ => norm_nonneg _) (mem_support_iff.mpr nz))).ne'

/-- If every nonzero biform of a fixed bidegree has a low term at every
unit center, the same bound holds on the full normalized relation closure.
The time scale may vanish in that closure. -/
theorem windowRegularLimitOrder {r l s : ℕ} (roots : Fin (r+1) → ℂ) (weights : Option (Fin r) → ℝ)
    (D H δ : ℝ) (one : 1 ≤ H) (positive : 0 < δ)
    (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))) (data : ∀ v ∈ V,
      bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ j, δ ≤ ‖v.2.2 j‖ ∧ ‖v.2.2 j‖ ≤ H)
    (jet : ∀ p : windowEquationParameters r l s → ℂ, map (eval p) (windowEquationFamily r l s) ≠ 0 →
      (∀ j : Fin r, p (.inl (some j)) ≠ 0) →
      ∃ m, Finsupp.weight weights m ≤ D ∧ (map (eval p) (windowClearedEquation l s roots)).coeff m ≠ 0) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation l s roots) (realizedWindowParameters l s V),
      ∃ m, Finsupp.weight weights m ≤ D ∧ v m ≠ 0 :=
  windowRegularLimitOrderOnClosure roots weights D H δ one positive V data (fun p _ => jet p)

/-- For every moving (1,s) family the spatial term costs at most
(2s+1)w. The estimate is independent of the time weight. -/
theorem leftLinearWindowLimitOrder {r : ℕ} (s : ℕ) (roots : Fin (r+1) → ℂ) (w ξ H δ : ℝ)
    (hw : 0 ≤ w) (one : 1 ≤ H) (positive : 0 < δ)
    (V : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ))) (data : ∀ v ∈ V,
      bidegree v.1 1 s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ j, δ ≤ ‖v.2.2 j‖ ∧ ‖v.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation 1 s roots) (realizedWindowParameters 1 s V),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤ (2*(s:ℝ)+1)*w ∧ v m ≠ 0 := by
  apply windowRegularLimitOrder roots _ _ H δ one positive V data
  intro p nz units
  obtain ⟨u,deg,coeff⟩ := leftLinearWindowSpatialJet roots p nz units
  refine ⟨_,?_,coeff⟩
  rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • Option.elim' (1-ξ) (fun _ : Fin r => w) i) (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul ..)]
  change u.sum (fun _ (c : ℕ) => c • w) ≤ _
  rw [Finsupp.sum_fintype u (fun _ (c : ℕ) => c • w) (fun _ => zero_nsmul w)]
  simp only [nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (show ((∑ j, u j : ℕ):ℝ) ≤ 2*(s:ℝ)+1 by exact_mod_cast deg) hw

end
end SquareFreeQuintic
