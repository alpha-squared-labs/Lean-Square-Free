/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBoundaryMoments
public import SquareFreeQuintic.Geometry.Sections.LeftLinear.LeftLinearWindowLimits
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowLimits

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Classical Topology
noncomputable section
universe u

private theorem boundaryOnSupport {h l s : ℕ} (P : BiPoly h) (degree : bidegree P l s)
    (Z : Fin h → ℂ) (v : Fin h → ℤ) :
    boundaryCoefficient P Z v = (∏ i, Z i^v i) *
      ∑ m ∈ (windowEquationSupport h l s).filter (fun m => ∀ i, (m (.inl i):ℤ)-2*m (.inr i) = v i),
        P.coeff m := by
  unfold boundaryCoefficient
  congr 1
  apply sum_subset
  · intro m hm
    obtain ⟨mem,row⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(memWindowEquationSupport m).mpr (degree m mem),row⟩
  · intro m hm missing
    exact notMem_support_iff.mp fun inside => missing (mem_filter.mpr ⟨inside,(mem_filter.mp hm).2⟩)

/-- A geometric contact bound passes to every limit of the original
normalized biforms at a unit center. The realizing branches can vary. -/
theorem windowParameterBoundaryContact {r l s d : ℕ} (S : Set (BiPoly (r+1)))
    (contact : windowFamilyBoundaryOrder (l := l) (s := s) S d)
    (H : ℝ) (one : 1 ≤ H) (W : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ)))
    (data : ∀ v ∈ W, v.1 ∈ S ∧ bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ H ∧ ∀ j, ‖v.2.2 j‖ ≤ H)
    (p : windowEquationParameters r l s → ℂ) (hp : p ∈ closure (realizedWindowParameters l s W))
    (Z : Fin (r+1) → ℂ) (units : ∀ i, Z i ≠ 0) :
    let A := fun e => boundaryCoefficient (map (eval p) (windowEquationFamily r l s)) Z (exponent (l := l) (s := s) e)
    A ≠ 0 → HasJet (l := l) (s := s) A d := by
  intro A
  obtain ⟨q,inside,conv⟩ := mem_closure_iff_seq_limit.mp hp
  choose v mem params using inside
  have encode (t : ℕ) : ∃ c : ℂ, c ≠ 0 ∧
      map (eval (q t)) (windowEquationFamily r l s) = C c*(v t).1 := by
    obtain ⟨_,degree,nz,sc,ct⟩ := data _ (mem t)
    rw [← params t]
    exact (windowEquationEncoding _ degree nz _ _ H one sc ct).2
  choose c _ eqn using encode
  apply contact (fun t => (v t).1) (fun t => (data _ (mem t)).1) (fun _ => Z) c A
  · let B := 1+‖Z‖+‖fun i => (Z i)⁻¹‖
    have pos : 0 < B := by dsimp [B]; positivity
    refine ⟨B,pos,fun _ i => ⟨?_,?_⟩⟩
    · have le := norm_le_pi_norm (fun i => (Z i)⁻¹) i
      simp only [norm_inv] at le
      rw [one_div,inv_le_comm₀ pos (norm_pos_iff.mpr (units i))]
      dsimp [B]; linarith [norm_nonneg Z]
    · dsimp [B]; linarith [norm_le_pi_norm Z i,norm_nonneg (fun i => (Z i)⁻¹)]
  · intro e
    let E := exponent (l := l) (s := s) e
    let Q := windowEquationFamily r l s
    let T := (windowEquationSupport (r+1) l s).filter (fun m => ∀ i, (m (.inl i):ℤ)-2*m (.inr i) = E i)
    let f (x : windowEquationParameters r l s → ℂ) := (∏ i, Z i^E i) * ∑ m ∈ T, eval x (Q.coeff m)
    have cont : Continuous f := continuous_const.mul (continuous_finsetSum _ (fun m _ => (Q.coeff m).continuous_eval))
    have atLimit (x) : boundaryCoefficient (map (eval x) Q) Z E = f x := by
      rw [boundaryOnSupport _ (windowEquationFamilyDegree r l s x)]
      simp only [f,Q,T,coeff_map]
    have atInput (t) : c t*boundaryCoefficient (v t).1 Z E = f (q t) := by
      rw [boundaryOnSupport _ (data _ (mem t)).2.1,mul_left_comm,mul_sum]
      dsimp only [f]; congr 1; apply sum_congr rfl; intro m _
      have eq := congrArg (fun P : BiPoly (r+1) => P.coeff m) (eqn t)
      simpa only [coeff_map,coeff_C_mul] using eq.symm
    change Tendsto (fun t => c t*boundaryCoefficient (v t).1 Z E) atTop (𝓝 (boundaryCoefficient (map (eval p) Q) Z E))
    simpa only [atInput,atLimit] using (show Tendsto (fun t => f (q t)) atTop (𝓝 (f p)) from (cont.tendsto _).comp conv)

/-- The birational (1,2) surface gives a purely spatial term
of weight at most 4w on the entire normalized closure. -/
theorem surfaceLeftQuadraticLimitOrder (θ : Fin 5 → ℂ) (I : Fin 3 ↪ Fin 5) (roots : Fin 3 → ℂ)
    (H w ξ : ℝ) (one : 1 ≤ H) (hw : 0 ≤ w) (W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)))
    (data : ∀ v ∈ W, birationalWindowRealized.{u} 2 1 2 θ I v.1 ∧ ‖v.2.1‖ ≤ H ∧
      ∀ j, 1/H ≤ ‖v.2.2 j‖ ∧ ‖v.2.2 j‖ ≤ H) :
    ∀ v ∈ pairedRelationLimits (windowClearedEquation 1 2 roots) (realizedWindowParameters 1 2 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 2 => w)) m ≤ 4*w ∧ v m ≠ 0 := by
  let S : Set (BiPoly 3) := {P | birationalWindowRealized.{u} 2 1 2 θ I P}
  have geom : windowFamilyBoundaryOrder (l := 1) (s := 2) S 4 := by
    intro P mem z c A bounds lim
    choose K fld alg D same full sec using mem
    exact @surfaceBoundaryContact K fld alg D I P z c A
      (fun t => ⟨(same t).trans (same 0).symm,full t,sec t⟩) bounds lim
  have degree (v) (hv : v ∈ W) : bidegree v.1 1 2 ∧ v.1 ≠ 0 := by
    obtain ⟨F,_,_,Z,_,_,sec⟩ := (data _ hv).1
    exact ⟨sec.1.1,fun h => sec.1.2.1 (h ▸ Ideal.zero_mem _)⟩
  apply windowRegularLimitOrderOnClosure roots _ _ H (1/H) one (by positivity) W
    (fun v hv => ⟨(degree v hv).1,(degree v hv).2,(data v hv).2⟩)
  intro p hp nz units
  let Z : Fin 3 → ℂ := Fin.cons 1 (fun j => p (.inl (some j)))
  have all (i) : Z i ≠ 0 := by cases i using Fin.cases with
                                | zero => exact one_ne_zero
                                | succ j => exact units j
  have bound := windowParameterBoundaryContact S geom H one W
    (fun v hv => ⟨(data v hv).1,(degree v hv).1,(degree v hv).2,(data v hv).2.1,fun j => ((data v hv).2.2 j).2⟩)
    p hp Z all
  obtain ⟨u,deg,jet⟩ := leftLinearWindowContactJet roots p units nz bound
  refine ⟨_,?_,jet⟩
  rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • Option.elim' (1-ξ) (fun _ : Fin 2 => w) i)
    (fun _ => zero_nsmul _) (fun _ _ _ => add_nsmul ..)]
  change u.sum (fun _ (c : ℕ) => c • w) ≤ _
  rw [Finsupp.sum_fintype u (fun _ (c : ℕ) => c • w) (fun _ => zero_nsmul w)]
  simp only [nsmul_eq_mul,← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg) hw

end
end SquareFreeQuintic
