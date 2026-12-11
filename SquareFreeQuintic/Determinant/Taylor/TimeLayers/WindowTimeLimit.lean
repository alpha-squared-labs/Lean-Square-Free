/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLayers
import all SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowNormalization
import Mathlib.Tactic

/-! The layered contact bound on the full normalized coefficient closure. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Metric MvPolynomial
open scoped Classical Topology
noncomputable section

private abbrev LayerCell (r l s : ℕ) := WindowTimeOrder l s × ExponentBox (r+1) l s

private abbrev Params (r l s : ℕ) := Option (Fin r) ⊕ LayerCell r l s

private def family {r l s : ℕ} (roots : Fin (r+1) → ℂ) :
    MvPolynomial (Option (Fin r)) (MvPolynomial (Params r l s) ℂ) :=
  windowTimeLayerPolynomial (l := l) (s := s) (fun i => C (roots i)) (X (.inl none))
    (fun i => X (.inl (some i))) (fun k e => X (.inr (k,e)))

private theorem specialize {r l s : ℕ} (roots : Fin (r+1) → ℂ) (p : Params r l s → ℂ) :
    map (eval p) (family (l := l) (s := s) roots) =
      windowTimeLayerPolynomial (l := l) (s := s) roots (p (.inl none))
        (fun j => p (.inl (some j))) (fun k e => p (.inr (k,e))) := by
  simp [family,windowTimeLayerPolynomialMap,Function.comp_def]

private theorem rescale {r l s : ℕ} (roots : Fin (r+1) → ℂ) (scale : ℂ) (center : Fin r → ℂ)
    (v : WindowTimeOrder l s → ExponentBox (r+1) l s → ℂ) (a : ℂ) :
    windowTimeLayerPolynomial (l := l) (s := s) roots scale center (fun k e => a*v k e) =
      C a*windowTimeLayerPolynomial (l := l) (s := s) roots scale center v := by
  simp only [windowTimeLayerPolynomial,MvPolynomial.C_mul]
  simp_rw [mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- On a moving family of actual cleared relations. The first surviving
scaled layer is detected on its homogeneous Laurent support.
The common time factors can degenerate along with the scale. -/
theorem windowTimeLayerLimitOrderOfInterpolation {r l s : ℕ} (roots : Fin (r+1) → ℂ) (z w D H : ℝ)
    (one : 1≤H) (hw : 0≤w) (d : WindowTimeOrder l s → ℕ)
    (fit : ∀ k, Interpolates (r+1) (l-2*k.val) (s-k.val) (d k) ∨ Interpolates r (l-2*k.val) (s-k.val) (d k))
    (bound : ∀ k, (k.val:ℝ)*z+(d k:ℝ)*w≤D)
    (S : Set (windowEquationParameters r l s → ℂ))
    (data : ∀ p∈S, ‖p (.inl none)‖≤H ∧ ∀ j : Fin r, 1/H≤‖p (.inl (some j))‖ ∧ ‖p (.inl (some j))‖≤H) :
    ∀ v∈pairedRelationLimits (windowClearedEquation l s roots) S,
      ∃ m,Finsupp.weight (Option.elim' z (fun _ : Fin r => w)) m≤D ∧ v m≠0 := by
  intro out member
  obtain ⟨seq,atSeq,limit⟩ := mem_closure_iff_seq_limit.mp member
  let F := windowClearedEquation l s roots
  have source (t : ℕ) : ∃ p∈S, map (eval p) F≠0 ∧ normalizedTaylorCoefficients (map (eval p) F)=seq t := by
    obtain ⟨_,⟨p,hp,rfl⟩,eq⟩ := atSeq t
    exact ⟨p,hp.1,hp.2,eq⟩
  choose p pin pn values using source
  let P (t : ℕ) := map (eval (p t)) (windowEquationFamily r l s)
  let a (t : ℕ) := p t (.inl none)
  let b (t : ℕ) (j : Fin r) := p t (.inl (some j))
  let v (t : ℕ) (i : LayerCell r l s) :=
    (a t)^i.1.val*(windowTimeQuotient (l := l) (s := s) roots (P t) i.2).coeff i.1.val
  have chart (t) : map (eval (p t)) F =
      windowTimeLayerPolynomial (l := l) (s := s) roots (a t) (b t) (fun k e => v t (k,e)) :=
    windowTimeLayerChart roots (p t)
  let mass (t : ℕ) := ∑ i : LayerCell r l s, ‖v t i‖
  have positive (t) : 0 < mass t := by
    obtain ⟨i,ne⟩ : ∃ i,v t i≠0 := by
      by_contra! zero
      exact pn t (by simp [chart,windowTimeLayerPolynomial,zero])
    exact (norm_pos_iff.mpr ne).trans_le (single_le_sum (fun j _ => norm_nonneg (v t j)) (mem_univ i))
  let params (t : ℕ) : Params r l s → ℂ :=
    Sum.elim (Option.elim' (a t) (b t)) (fun i => ((mass t)⁻¹:ℝ) • v t i)
  have norms (t) (i) : ‖params t (.inr i)‖=‖v t i‖/mass t := by
    change ‖((mass t)⁻¹:ℝ) • v t i‖=_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (positive t).le),div_eq_inv_mul]
  have radius : 0<H := zero_lt_one.trans_le one
  have ball (t) : params t ∈ closedBall 0 H := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg radius.le]
    rintro (o|i)
    · cases o with
      | none => exact (data _ (pin t)).1
      | some j => exact ((data _ (pin t)).2 j).2
    · rw [norms]
      exact ((div_le_one (positive t)).mpr (single_le_sum (fun j _ => norm_nonneg (v t j)) (mem_univ i))).trans one
  obtain ⟨p₀,_,ix,inc,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq ball
  have coord j := tendsto_pi_nhds.mp conv j
  have nonzeroCenter (j : Fin r) : p₀ (.inl (some j))≠0 := by
    have low (t) : 1/H≤‖params (ix t) (.inl (some j))‖ := ((data _ (pin (ix t))).2 j).1
    exact norm_pos_iff.mp ((one_div_pos.mpr radius).trans_le
      (ge_of_tendsto (coord (.inl (some j))).norm (Eventually.of_forall low)))
  have live : ∃ i : LayerCell r l s, p₀ (.inr i)≠0 := by
    by_contra! killed
    have massOne (t) : ∑ i : LayerCell r l s, ‖params t (.inr i)‖=1 := by
      simp only [norms,← sum_div]
      exact div_self (positive t).ne'
    have continuous : Continuous (fun q : Params r l s → ℂ => ∑ i : LayerCell r l s, ‖q (.inr i)‖) := by fun_prop
    have limitOne : Tendsto (fun t => ∑ i : LayerCell r l s, ‖params (ix t) (.inr i)‖) atTop (𝓝 1) :=
      by simp [massOne]
    have eqn := tendsto_nhds_unique (continuous.continuousAt.tendsto.comp conv) limitOne
    simp [killed] at eqn
  have supported (k : WindowTimeOrder l s) (e : ExponentBox (r+1) l s)
      (hn : p₀ (.inr (k,e))≠0) :
      exponent (l := l) (s := s) e∈laurentSupport (r+1) (l-2*k.val) (s-k.val) ∧
        (∑ i, exponent (l := l) (s := s) e i) = (l:ℤ)-2*s := by
    by_contra off
    have killed (t) : (windowTimeQuotient (l := l) (s := s) roots (P t) e).coeff k.val=0 :=
      by by_contra nz; exact off (windowTimeQuotientSupport roots (P t) (windowEquationFamilyDegree r l s (p t)) e nz).2
    have zero (t) : params (ix t) (.inr (k,e))=0 := by simp [params,v,killed]
    exact hn (tendsto_nhds_unique (coord (.inr (k,e))) (by simp [zero]))
  let pred (n : ℕ) := ∃ k : WindowTimeOrder l s, k.val=n ∧ ∃ e,p₀ (.inr (k,e))≠0
  have hasLayer : ∃ n, pred n := by
    obtain ⟨⟨k,e⟩,h⟩ := live
    exact ⟨k.val,k,rfl,e,h⟩
  obtain ⟨k,first,atK⟩ := Nat.find_spec hasLayer
  have lower (j : WindowTimeOrder l s) (lt : j.val<k.val) (e : ExponentBox (r+1) l s) :
      p₀ (.inr (j,e))=0 := by
    by_contra nz
    exact Nat.find_min hasLayer (first ▸ lt) ⟨j,rfl,e,nz⟩
  let Q := map (eval p₀) (family (l := l) (s := s) roots)
  obtain ⟨u,ud,coeff⟩ := windowTimeLayerJetOfInterpolation roots (p₀ (.inl none)) (fun j => p₀ (.inl (some j)))
    nonzeroCenter (fun j e => p₀ (.inr (j,e))) k lower atK (supported k) (fit k)
  let m := u.optionElim k.val
  have liveCoeff : Q.coeff m≠0 := by simpa only [Q,specialize,m] using coeff
  have qn : Q≠0 := fun zero => liveCoeff (by simp [zero])
  have reform (t) : map (eval (params t)) (family (l := l) (s := s) roots) =
      C (((mass t)⁻¹:ℝ):ℂ)*map (eval (p t)) F := by
    rw [specialize,chart]
    change windowTimeLayerPolynomial (l := l) (s := s) roots (a t) (b t)
      (fun k e => ((mass t)⁻¹:ℝ) • v t (k,e)) = _
    simpa only [Complex.real_smul] using
      rescale roots (a t) (b t) (fun k e => v t (k,e)) (((mass t)⁻¹:ℝ):ℂ)
  have close₀ := ((normalizedTaylorRegular (family (l := l) (s := s) roots)).2 p₀ qn).tendsto.comp conv
  have close₁ : Tendsto (fun t => normalizedTaylorCoefficients (map (eval (params (ix t))) (family (l := l) (s := s) roots)))
      atTop (𝓝 out) := by
    have eqn (t) : normalizedTaylorCoefficients (map (eval (params t)) (family (l := l) (s := s) roots)) = seq t := by
      rw [reform,posScale _ _ (inv_pos.mpr (positive t)),values]
    simpa only [eqn,Function.comp_def] using limit.comp inc.tendsto_atTop
  rw [← tendsto_nhds_unique close₀ close₁]
  refine ⟨m,?_,div_ne_zero liveCoeff ?_⟩
  · rw [Finsupp.weight_eq_sum,Fintype.sum_option]
    simp only [m,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,Option.elim'_none,
      Option.elim'_some,nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
    have order : ((∑ j,u j : ℕ):ℝ) ≤ (d k:ℝ) := by exact_mod_cast ud
    linarith only [mul_le_mul_of_nonneg_right order hw,bound k]
  · exact_mod_cast ((norm_pos_iff.mpr liveCoeff).trans_le (single_le_sum (fun j _ => norm_nonneg (Q.coeff j))
      (mem_support_iff.mpr liveCoeff))).ne'

/-- The original contact criterion using all Laurent indices. -/
theorem windowTimeLayerLimitOrder {r l s : ℕ} (roots : Fin (r+1) → ℂ) (z w D H : ℝ)
    (one : 1≤H) (hw : 0≤w) (d : WindowTimeOrder l s → ℕ)
    (fit : ∀ k, Interpolates (r+1) (l-2*k.val) (s-k.val) (d k))
    (bound : ∀ k, (k.val:ℝ)*z+(d k:ℝ)*w≤D)
    (S : Set (windowEquationParameters r l s → ℂ))
    (data : ∀ p∈S, ‖p (.inl none)‖≤H ∧ ∀ j : Fin r, 1/H≤‖p (.inl (some j))‖ ∧ ‖p (.inl (some j))‖≤H) :
    ∀ v∈pairedRelationLimits (windowClearedEquation l s roots) S,
      ∃ m,Finsupp.weight (Option.elim' z (fun _ : Fin r => w)) m≤D ∧ v m≠0 :=
  windowTimeLayerLimitOrderOfInterpolation roots z w D H one hw d (fun k => Or.inl (fit k)) bound S data

end
end SquareFreeQuintic
