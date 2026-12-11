/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowChart

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter Metric
open scoped Classical Topology
noncomputable section

private abbrev E (r l : ℕ) := ExponentBox (r+1) l 1
private abbrev Params (r l : ℕ) := Option (Fin r) ⊕ (Bool × E r l)
private def family (r l : ℕ) : MvPolynomial (Option (Fin r)) (MvPolynomial (Params r l) ℂ) :=
  ∑ e : E r l, (C (X (.inr (false,e)))+X none*C (X (.inr (true,e))))*
    ∏ j : Fin r, (1+C (X (.inl (some j)))*X (some j))^(e j.succ).val

private theorem specialize {r l : ℕ} (p : Params r l → ℂ) : map (eval p) (family r l) =
    rightLinearWindowLayers (fun j => p (.inl (some j))) (fun e => p (.inr (false,e))) (fun e => p (.inr (true,e))) := by
  simp [family,rightLinearWindowLayers,windowBinomialColumn,Fintype.prod_option]

private theorem posScale {σ : Type*} (Q : MvPolynomial σ ℂ) (a : ℝ) (pos : 0 < a) :
    normalizedTaylorCoefficients (C (a:ℂ)*Q) = normalizedTaylorCoefficients Q := by
  have nz : (a:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have supp : (C (a:ℂ)*Q).support = Q.support := by ext m; simp [mem_support_iff,coeff_C_mul,nz]
  funext m
  simp only [normalizedTaylorCoefficients,supp,coeff_C_mul,norm_mul,← mul_sum,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pos,Complex.ofReal_mul]
  rw [mul_div_mul_left _ _ nz]

private theorem rescale {r l : ℕ} (b : Fin r → ℂ) (A B : E r l → ℂ) (a : ℂ) :
    rightLinearWindowLayers b (fun e => a*A e) (fun e => a*B e) = C a*rightLinearWindowLayers b A B := by
  simp only [rightLinearWindowLayers,mul_sum,map_mul]
  apply sum_congr rfl; intro e _; ring

/-- Normalize both Laurent layers together, then extract a common
subsequence of those layers, inverse centers and time scales. This
proves the sharp weight bound for coefficient limits of the original
cleared equations, even when the biform limit lies in the boundary ideal. -/
theorem rightLinearWindowNormalizedLimit {r l d : ℕ} (S : Set (BiPoly (r+1))) (contact : windowFamilyBoundaryOrder (l := l) (s := 1) S d)
    (P : ℕ → BiPoly (r+1)) (member : ∀ t, P t ∈ S) (degree : ∀ t, bidegree (P t) l 1) (pn : ∀ t, P t ≠ 0)
    (s : ℕ → ℂ) (z : ℕ → Fin r → ℂ) (roots : Fin (r+1) → ℂ) (H w ξ : ℝ)
    (one : 1 ≤ H) (hw : 0 ≤ w) (sc : ∀ t, ‖s t‖ ≤ H)
    (bounds : ∀ t j, 1/H ≤ ‖z t j‖ ∧ ‖z t j‖ ≤ H)
    (v : ((Option (Fin r)) →₀ ℕ) → ℂ) :
    let Q := fun t => map (eval (windowEquationParameter (P t) (s t) (z t))) (windowClearedEquation l 1 roots)
    (∀ t, Q t ≠ 0) → Tendsto (fun t => normalizedTaylorCoefficients (Q t)) atTop (𝓝 v) →
    ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤ max (d*w) (1-ξ+((l-2:ℕ):ℝ)*w) ∧ v m ≠ 0 := by
  intro Q qn lim
  have hp := zero_lt_one.trans_le one
  have small := one_div_pos.mpr hp
  have units t j := norm_pos_iff.mp (small.trans_le (bounds t j).1)
  let Z (t : ℕ) : Fin (r+1) → ℂ := Fin.cons 1 (z t)
  let V := exponent (h := r+1) (l := l) (s := 1)
  choose g gn eqn using fun t => rightLinearWindowChartLayers (P t) (degree t) (pn t) roots (s t) (z t)
    (units t) H one (sc t) (fun j => (bounds t j).2)
  let C₀ t (i : Bool × E r l) : ℂ := if i.1 then -(s t)*(g t*externalCoefficient (P t) (Z t) roots (V i.2))
    else g t*boundaryCoefficient (P t) (Z t) (V i.2)
  let b t (j : Fin r) := (z t j)⁻¹
  have eqQ t : Q t = rightLinearWindowLayers (b t) (fun e => C₀ t (false,e)) (fun e => C₀ t (true,e)) := eqn t
  let mass t := ∑ i, ‖C₀ t i‖
  have pos t : 0 < mass t := by
    obtain ⟨i,nz⟩ : ∃ i, C₀ t i ≠ 0 := by
      by_contra! bad; exact qn t (by simp [eqQ,bad,rightLinearWindowLayers])
    exact (norm_pos_iff.mpr nz).trans_le (single_le_sum (f := fun j => ‖C₀ t j‖) (fun _ _ => norm_nonneg _) (mem_univ i))
  let a t := (mass t)⁻¹
  let p t : Params r l → ℂ := Sum.elim (Option.elim' (s t) (b t)) (fun i => (a t:ℂ)*C₀ t i)
  have ncoeff t i : ‖p t (.inr i)‖ = ‖C₀ t i‖/mass t := by
    change ‖((a t:ℝ):ℂ)*C₀ t i‖ = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos t)),div_eq_inv_mul]
  have cavity t : p t ∈ closedBall 0 H := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hp.le]
    rintro (o|i)
    · cases o with
      | none => exact sc t
      | some j =>
        change ‖(z t j)⁻¹‖ ≤ H
        rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (units t j)),mul_comm]
        exact (div_le_iff₀ hp).mp (bounds t j).1
    · rw [ncoeff]
      exact ((div_le_one (pos t)).mpr (single_le_sum (fun j _ => norm_nonneg (C₀ t j)) (mem_univ i))).trans one
  obtain ⟨p₀,_,k,inc,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq cavity
  have coord j := tendsto_pi_nhds.mp conv j
  have survives : (fun e => p₀ (.inr (false,e))) ≠ 0 ∨ (fun e => p₀ (.inr (true,e))) ≠ 0 := by
    by_contra! bad
    have all (i : Bool × E r l) : p₀ (.inr i) = 0 := by rcases i with ⟨h,e⟩; cases h <;> first | exact congrFun bad.1 e | exact congrFun bad.2 e
    have cont : Continuous (fun y : Params r l → ℂ => ∑ i : Bool × E r l, ‖y (.inr i)‖) := by fun_prop
    have eq1 t : ∑ i, ‖p t (.inr i)‖ = 1 := by
      simp only [ncoeff,← sum_div]; exact div_self (pos t).ne'
    have atOne : Tendsto (fun t => ∑ i, ‖p (k t) (.inr i)‖) atTop (𝓝 1) := by simp [eq1]
    have eq := tendsto_nhds_unique (cont.continuousAt.tendsto.comp conv) atOne
    simp [all] at eq
  have bn j : p₀ (.inl (some j)) ≠ 0 := by
    have lower t : 1/H ≤ ‖p (k t) (.inl (some j))‖ := by
      change 1/H ≤ ‖(z (k t) j)⁻¹‖
      rw [norm_inv,← one_div]
      exact one_div_le_one_div_of_le (norm_pos_iff.mpr (units _ _)) (bounds _ _).2
    exact norm_pos_iff.mp (small.trans_le (ge_of_tendsto ((coord (.inl (some j))).norm) (Eventually.of_forall lower)))
  let h t : ℂ := (a (k t):ℂ)*g (k t)
  have bound4 : ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ t i, 1/H₀ ≤ ‖Z (k t) i‖ ∧ ‖Z (k t) i‖ ≤ H₀ := by
    refine ⟨H,hp,fun t i => ?_⟩
    cases i using Fin.cases with
    | zero => simpa [Z] using And.intro ((div_le_one hp).mpr one) one
    | succ i => exact bounds _ _
  have al e : Tendsto (fun t => h t*boundaryCoefficient (P (k t)) (Z (k t)) (V e)) atTop (𝓝 (p₀ (.inr (false,e)))) := by
    simpa only [p,C₀,Function.comp_apply,Sum.elim_inr,Bool.false_eq_true,ite_false,h,mul_assoc] using coord (.inr (false,e))
  have bl e : Tendsto (fun t => -(s (k t))*(h t*externalCoefficient (P (k t)) (Z (k t)) roots (V e))) atTop (𝓝 (p₀ (.inr (true,e)))) := by
    convert coord (.inr (true,e)) using 1
    funext t; change _ = (a (k t):ℂ)*(-(s (k t))*(g (k t)*_)); dsimp [h]; ring
  have jet := contact (P ∘ k) (fun t => member (k t)) (Z ∘ k) h _ bound4 al
  obtain ⟨m,cost,nz⟩ := rightLinearWindowMovingJet (P ∘ k) (fun t => degree (k t)) (Z ∘ k) h (s ∘ k) _ roots _ _ _ w ξ hw
    jet bn (coord (.inl none)) al bl survives
  have low : (map (eval p₀) (family r l)).coeff m ≠ 0 := by simpa only [specialize] using nz
  have fn : map (eval p₀) (family r l) ≠ 0 := fun hz => low (by simp [hz])
  have eqf t : map (eval (p t)) (family r l) = C (a t:ℂ)*Q t := by
    rw [specialize,eqQ,← rescale]; rfl
  have left := ((normalizedTaylorRegular (family r l)).2 p₀ fn).tendsto.comp conv
  have same : Tendsto (fun t => normalizedTaylorCoefficients (map (eval (p (k t))) (family r l))) atTop (𝓝 v) := by
    have unchanged t : normalizedTaylorCoefficients (map (eval (p t)) (family r l)) = normalizedTaylorCoefficients (Q t) := by
      rw [eqf]; exact posScale _ _ (inv_pos.mpr (pos t))
    simp only [unchanged]
    exact lim.comp inc.tendsto_atTop
  rw [← tendsto_nhds_unique left same]
  refine ⟨m,cost,div_ne_zero low ?_⟩
  exact_mod_cast ((norm_pos_iff.mpr low).trans_le (single_le_sum (f := fun j => ‖(map (eval p₀) (family r l)).coeff j‖)
    (fun _ _ => norm_nonneg _) (mem_support_iff.mpr low))).ne'


/-- Normalize both Laurent layers together, then extract a common
subsequence of those layers, inverse centers and time scales. This
proves the sharp weight bound for coefficient limits of the original
cleared equations, even when the biform limit lies in the boundary ideal. -/
theorem quadraticWindowNormalizedLimit {d : ℕ} (S : Set (BiPoly 4)) (contact : windowFamilyBoundaryOrder (l := 2) (s := 1) S d)
    (P : ℕ → BiPoly 4) (member : ∀ t, P t ∈ S) (degree : ∀ t, bidegree (P t) 2 1) (pn : ∀ t, P t ≠ 0)
    (s : ℕ → ℂ) (z : ℕ → Fin 3 → ℂ) (roots : Fin 4 → ℂ) (H w ξ : ℝ)
    (one : 1 ≤ H) (hw : 0 ≤ w) (sc : ∀ t, ‖s t‖ ≤ H)
    (bounds : ∀ t j, 1/H ≤ ‖z t j‖ ∧ ‖z t j‖ ≤ H)
    (v : ((Option (Fin 3)) →₀ ℕ) → ℂ) :
    let Q := fun t => map (eval (windowEquationParameter (P t) (s t) (z t))) (windowClearedEquation 2 1 roots)
    (∀ t, Q t ≠ 0) → Tendsto (fun t => normalizedTaylorCoefficients (Q t)) atTop (𝓝 v) →
    ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (d*w) (1-ξ) ∧ v m ≠ 0 := by
  simpa only [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero] using
    rightLinearWindowNormalizedLimit S contact P member degree pn s z roots H w ξ one hw sc bounds v

end
end SquareFreeQuintic
