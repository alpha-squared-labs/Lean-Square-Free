/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBoundaryInterpolation
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBinomialColumn
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowPencil

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Classical Topology
noncomputable section

/-- The two coefficient layers of a centered, cleared (2,1) equation. -/
def quadraticWindowLayers (b : Fin 3 → ℂ) (A B : ExponentBox 4 2 1 → ℂ) :
    MvPolynomial (Option (Fin 3)) ℂ :=
  ∑ e, (C (A e)+X none*C (B e))*windowBinomialColumn b e

/-- A surviving boundary layer supplies a spatial jet at the given order bound.
If only the time layer survives and its Laurent exponent is zero, the
coefficient of the pure time variable detects it. -/
theorem quadraticWindowLayerJet {d : ℕ} (b : Fin 3 → ℂ) (A B : ExponentBox 4 2 1 → ℂ)
    (units : ∀ j, b j ≠ 0) (w ξ : ℝ) (hw : 0 ≤ w)
    (slice : ∀ e, A e ≠ 0 → ∑ i, exponent (l := 2) (s := 1) e i = (2:ℤ)-2*1)
    (jet : A ≠ 0 → HasJet (l := 2) (s := 1) A d)
    (pole : A = 0 → ∀ e, e ≠ (fun _ => (2:Fin 5)) → B e = 0) (survives : A ≠ 0 ∨ B ≠ 0) :
    ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (d*w) (1-ξ) ∧
      (quadraticWindowLayers b A B).coeff m ≠ 0 := by
  by_cases nz : A ≠ 0
  · obtain ⟨u,degree,hn⟩ := projectiveWindowBoundaryJet (r := 3) A slice (jet nz)
    let m : Option (Fin 3) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Option.elim' 0 u)
    have time : m none = 0 := rfl
    have direction (i) : m (some i) = u i := rfl
    refine ⟨m,le_trans ?_ (le_max_left ..),?_⟩
    · rw [Finsupp.weight_eq_sum,Fintype.sum_option]
      simp only [time,direction,Option.elim'_some,Option.elim'_none,nsmul_eq_mul,Nat.cast_zero,zero_mul,zero_add,← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (show ((∑ j, u j : ℕ):ℝ) ≤ d by exact_mod_cast degree) hw
    · have unitProd : (∏ j, b j^u j) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (units i))
      unfold quadraticWindowLayers
      simp only [coeff_sum,add_mul,mul_assoc,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C_mul,coeff_X_mul',Finsupp.mem_support_iff,
        time,ne_self_iff_false,ite_false,add_zero,windowBinomialColumnCoeff,ite_true,direction]
      simp only [← mul_assoc,← sum_mul]
      exact mul_ne_zero hn unitProd
  · have az := not_not.mp nz
    have bn := survives.resolve_left nz
    let e₀ : ExponentBox 4 2 1 := fun _ => 2
    have single : B e₀ ≠ 0 := by
      intro zero; apply bn; funext e
      by_cases he : e=e₀
      · simpa [he] using zero
      · exact pole az e he
    refine ⟨Finsupp.single none 1,?_,?_⟩
    · simpa only [Finsupp.weight_single,one_nsmul,Option.elim'_none] using le_max_right (d*w) (1-ξ)
    · unfold quadraticWindowLayers
      rw [sum_eq_single e₀]
      · simp only [az,Pi.zero_apply,map_zero,zero_add,mul_assoc]
        rw [← add_zero (Finsupp.single none 1),coeff_X_mul,coeff_C_mul,windowBinomialColumnCoeff]
        simpa using single
      · intro e _ ne; simp [az,pole az e ne]
      · simp

/-- Transfer a spatial boundary bound to the full (2,1) pencil.
The scale in the time substitution may tend to zero. -/
theorem quadraticWindowMovingJet {d : ℕ} (P : ℕ → BiPoly 4)
    (z : ℕ → Fin 4 → ℂ) (c s : ℕ → ℂ) (s₀ : ℂ) (roots : Fin 4 → ℂ)
    (b : Fin 3 → ℂ) (A B : ExponentBox 4 2 1 → ℂ) (w ξ : ℝ) (hw : 0 ≤ w)
    (degree : ∀ t, bidegree (P t) 2 1) (jet : A ≠ 0 → HasJet (l := 2) (s := 1) A d)
    (units : ∀ j, b j ≠ 0) (scale : Tendsto s atTop (𝓝 s₀))
    (boundary : ∀ e, Tendsto (fun t => c t*boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e)) atTop (𝓝 (A e)))
    (external : ∀ e, Tendsto (fun t => -(s t)*(c t*externalCoefficient (P t) (z t) roots (exponent (l := 2) (s := 1) e))) atTop (𝓝 (B e)))
    (survives : A ≠ 0 ∨ B ≠ 0) :
    ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (d*w) (1-ξ) ∧
      (quadraticWindowLayers b A B).coeff m ≠ 0 := by
  apply quadraticWindowLayerJet b A B units w ξ hw _ _ _ survives
  · intro e hn
    by_contra off
    have van (t) := windowLaurentSlice (P t) (degree t) (z t) 1 _ off
    have zero (t) : boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e) = 0 := by
      simpa [externalCoefficient,boundaryCoefficient] using van t
    exact hn (tendsto_nhds_unique (boundary e) (by simp [zero]))
  · exact jet
  · intro az e he
    obtain ⟨i,row⟩ := quadraticWindowTimeAtPole roots e he
    have eqn t : c t*externalCoefficient (P t) (z t) roots (exponent (l := 2) (s := 1) e) =
        roots i*(c t*boundaryCoefficient (P t) (z t) (exponent (l := 2) (s := 1) e)) := by
      rw [row (P t) (degree t)]; ring
    have lim := scale.neg.mul ((boundary e).const_mul (roots i))
    exact tendsto_nhds_unique (external e) (by simpa only [eqn,az,Pi.zero_apply,mul_zero] using lim)

end
end SquareFreeQuintic
