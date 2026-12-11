/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.WindowGridCell

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Metric
noncomputable section
open scoped Classical Topology

/-- The common support of every projected equation of bidegree (l,s). -/
def windowEquationSupport (h l s : ℕ) : Finset ((Fin h ⊕ Fin h) →₀ ℕ) :=
  (univ.image (fun f : Fin h ⊕ Fin h → Fin (l+s+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (f i).val))).filter
      fun m => (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = s

theorem memWindowEquationSupport {h l s : ℕ} (m : (Fin h ⊕ Fin h) →₀ ℕ) :
    m ∈ windowEquationSupport h l s ↔ (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = s := by
  refine ⟨fun hm => (mem_filter.mp hm).2,fun dim => mem_filter.mpr ⟨?_,dim⟩⟩
  have bound (i) : m i < l+s+1 := by
    cases i with
    | inl i => have := single_le_sum_of_canonicallyOrdered (f := fun i => m (.inl i)) (mem_univ i); omega
    | inr i => have := single_le_sum_of_canonicallyOrdered (f := fun i => m (.inr i)) (mem_univ i); omega
  exact mem_image.mpr ⟨fun i => ⟨m i,bound i⟩,mem_univ _,Finsupp.ext (fun _ => rfl)⟩

/-- Time, the r center coordinates, and all coefficients of the bounded biform. -/
abbrev windowEquationParameters (r l s : ℕ) := Option (Fin r) ⊕ ↥(windowEquationSupport (r+1) l s)

def windowEquationFamily (r l s : ℕ) :
    MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial (windowEquationParameters r l s) ℂ) :=
  ∑ m : ↥(windowEquationSupport (r+1) l s), monomial m.val (X (.inr m))

theorem windowEquationFamilyCoeff (r l s : ℕ) (p : windowEquationParameters r l s → ℂ)
    (m : (Fin (r+1) ⊕ Fin (r+1)) →₀ ℕ) :
    (map (eval p) (windowEquationFamily r l s)).coeff m =
      if hm : m ∈ windowEquationSupport (r+1) l s then p (.inr ⟨m,hm⟩) else 0 := by
  simp only [windowEquationFamily,map_sum,map_monomial,eval_X,coeff_sum,coeff_monomial]
  split_ifs with hm
  · rw [sum_eq_single (⟨m,hm⟩ : ↥(windowEquationSupport (r+1) l s))]
    · simp
    · intro i _ ne
      simp [show i.val ≠ m from fun eq => ne (Subtype.ext eq)]
    · simp
  · apply sum_eq_zero
    intro i _
    have ne : i.val ≠ m := fun eq => hm (eq ▸ i.property)
    simp [ne]

theorem windowEquationFamilyDegree (r l s : ℕ) (p : windowEquationParameters r l s → ℂ) :
    bidegree (map (eval p) (windowEquationFamily r l s)) l s := by
  intro m hm
  apply (memWindowEquationSupport m).mp
  by_contra bad
  exact (mem_support_iff.mp hm) (by simp [windowEquationFamilyCoeff,bad])

/-- Encoding an equation uses its coefficient norm sum before adding the
time scale and the cell center. -/
def windowEquationParameter {r l s : ℕ} (P : BiPoly (r+1)) (scale : ℂ) (center : Fin r → ℂ) :
    windowEquationParameters r l s → ℂ :=
  Sum.elim (Option.elim' scale center) (fun m => normalizedTaylorCoefficients P m.val)

/-- Every genuine equation occurs in the fixed closed ball, up to a nonzero
scalar. No bound on its original coefficients or denominators is required. -/
theorem windowEquationEncoding {r l s : ℕ} (P : BiPoly (r+1)) (degree : bidegree P l s) (nz : P ≠ 0)
    (scale : ℂ) (center : Fin r → ℂ) (R : ℝ) (one : 1 ≤ R) (sc : ‖scale‖ ≤ R) (ct : ∀ i, ‖center i‖ ≤ R) :
    let p := windowEquationParameter (l := l) (s := s) P scale center
    p ∈ closedBall 0 R ∧ ∃ c : ℂ, c ≠ 0 ∧ map (eval p) (windowEquationFamily r l s) = C c*P := by
  intro p
  let N := ∑ i ∈ P.support, ‖P.coeff i‖
  have coeff (i) : ‖P.coeff i‖ ≤ N := by
    by_cases hi : i ∈ P.support
    · exact single_le_sum (fun j _ => norm_nonneg (P.coeff j)) hi
    · rw [notMem_support_iff.mp hi,norm_zero]
      exact sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨i,hi⟩ := MvPolynomial.ne_zero_iff.mp nz
  have np := (norm_pos_iff.mpr hi).trans_le (coeff i)
  refine ⟨?_,(N:ℂ)⁻¹,inv_ne_zero (by exact_mod_cast np.ne'),?_⟩
  · rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans one)]
    rintro (o|m)
    · cases o with
      | none => exact sc
      | some i => exact ct i
    · change ‖P.coeff m.val/(N:ℂ)‖ ≤ R
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np]
      exact ((div_le_one np).mpr (coeff _)).trans one
  · ext m
    rw [windowEquationFamilyCoeff,coeff_C_mul]
    split_ifs with hm
    · change P.coeff m/(N:ℂ) = (N:ℂ)⁻¹*P.coeff m
      rw [div_eq_inv_mul]
    · rw [notMem_support_iff.mp (fun mem => hm ((memWindowEquationSupport m).2 (degree m mem))),mul_zero]

/-- The normalized coefficients vary continuously at each parameter with
nonzero specialization, an open condition on the parameter space. -/
theorem normalizedTaylorRegular {τ π : Type*} (F : MvPolynomial τ (MvPolynomial π ℂ)) :
    IsOpen {p : π → ℂ | map (eval p) F ≠ 0} ∧ ∀ p : π → ℂ, map (eval p) F ≠ 0 →
      ContinuousAt (fun q => normalizedTaylorCoefficients (map (eval q) F)) p := by
  let f (p : π → ℂ) := map (eval p) F
  let mass (p : π → ℂ) := ∑ m ∈ F.support, ‖eval p (F.coeff m)‖
  have cm : Continuous mass := continuous_finsetSum _ fun m _ => (F.coeff m).continuous_eval.norm
  have mass_eq (p : π → ℂ) : (∑ m ∈ (f p).support, ‖(f p).coeff m‖) = mass p := by
    change _ = ∑ m ∈ F.support, ‖eval p (F.coeff m)‖
    simp_rw [← coeff_map]
    exact sum_subset (support_map_subset _ _) fun m _ hm => by simp [notMem_support_iff.mp hm]
  have pos (p) : f p ≠ 0 ↔ 0 < mass p := by
    rw [← mass_eq]
    constructor
    · intro nz
      obtain ⟨i,hi⟩ := MvPolynomial.ne_zero_iff.mp nz
      exact (norm_pos_iff.mpr hi).trans_le (single_le_sum (fun j _ => norm_nonneg ((f p).coeff j)) (mem_support_iff.mpr hi))
    · intro h eqn; simp [eqn] at h
  let g := fun p => normalizedTaylorCoefficients (f p)
  have continuity (p) (nz : f p ≠ 0) : ContinuousAt g p := by
    apply continuousAt_pi.mpr
    intro m
    have denom : (mass p:ℂ) ≠ 0 := by exact_mod_cast ((pos p).mp nz).ne'
    change ContinuousAt (fun y => (f y).coeff m/((∑ i ∈ (f y).support, ‖(f y).coeff i‖ : ℝ):ℂ)) p
    simp_rw [mass_eq]
    simp only [f,coeff_map]
    exact (F.coeff m).continuous_eval.continuousAt.div (Complex.continuous_ofReal.comp cm).continuousAt denom
  have opened : IsOpen {p | f p ≠ 0} := by
    simp_rw [pos]
    exact isOpen_lt continuous_const cm
  exact ⟨opened,continuity⟩

/-- Every normalized limit from a compact set of parameters with nonzero
specializations is attained by a parameter in the same set. -/
theorem compactWindowRelationLimits {τ π : Type*} (F : MvPolynomial τ (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (nz : ∀ p ∈ S, map (eval p) F ≠ 0) :
    ∀ z ∈ pairedRelationLimits F S, ∃ p ∈ S, normalizedTaylorCoefficients (map (eval p) F) = z := by
  let f (p : π → ℂ) := normalizedTaylorCoefficients (map (eval p) F)
  have closed : IsClosed (f '' S) := (compact.image_of_continuousOn
    (fun p hp => ((normalizedTaylorRegular F).2 p (nz p hp)).continuousWithinAt)).isClosed
  apply closure_minimal _ closed
  rintro _ ⟨_,⟨p,⟨mem,_⟩,rfl⟩,rfl⟩
  exact ⟨p,mem,rfl⟩

/-- Passing to the compact parameter closure preserves exactly the limits
of the normalized cleared polynomials, even at parameters at which the
unscaled polynomial becomes zero. -/
theorem pairedRelationLimitsClosure {τ π : Type*} (F : MvPolynomial τ (MvPolynomial π ℂ)) (S : Set (π → ℂ)) :
    pairedRelationLimits F (closure S) = pairedRelationLimits F S := by
  classical
  let f (p : π → ℂ) := map (eval p) F
  let g := fun p => normalizedTaylorCoefficients (f p)
  obtain ⟨opened,continuity⟩ := normalizedTaylorRegular F
  have formula (A : Set (π → ℂ)) : pairedRelationLimits F A = closure (g '' ({p | f p ≠ 0} ∩ A)) := by
    rw [pairedRelationLimits,Set.image_image]
    congr 2
    ext p
    exact and_comm
  rw [formula,formula]
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨p,hp,rfl⟩
    exact mem_closure_image (continuity p hp.1) (opened.inter_closure hp)
  · exact closure_mono (Set.image_mono (Set.inter_subset_inter_right _ subset_closure))

end
end SquareFreeQuintic
