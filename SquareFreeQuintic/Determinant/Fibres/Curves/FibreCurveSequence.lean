/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Surfaces.FibreSurfaceSequence
public import SquareFreeQuintic.Determinant.Fibres.Curves.FibreCurveJets
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreCurveWindowRay
import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertLimit

/-! From the curve-base Hilbert limit to finite column bounds in every embedding. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

/-- The curve base and the balanced chart centre are taken along the same
subsequence. The chosen column length and saving apply to the original
bihomogeneous sections at all embeddings. -/
theorem fibreCurveSequenceBudgetOfRay {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (right : Bool) (K : ℕ → Type) [Kfield : ∀ n, Field (K n)] [Kalg : ∀ n, Algebra ℂ (K n)]
    (D : ∀ n, Branch (K n)) (e : ℕ) (d : ℕ → ℕ) (vol : 0 < mixedVolume 2 d 1 1)
    (dim : ∀ n, Algebra.trdeg ℂ (K n) = 2) (mixed : ∀ n, MixedDegrees (D n) 2 d)
    (curve : ∀ n, projectedDegree (if right then (D n).b else (D n).a) 1 e)
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ)
    (large : Tendsto X atTop atTop) (w : ℝ) (wp : 0 < w) (mesh : ∀ n, (X n)^w ≤ (M n:ℝ))
    (a b : ℕ) (ap : 0 < a) (bp : 0 < b) (h ρ : ℝ) (cutoff : ℝ → ℝ → ℝ)
    (strict : (3/2:ℝ)*h/√(mixedVolume 2 d 1 ((b:ℝ)/a))-√(w/(e:ℝ)) < ρ)
    (heights : ∀ n, (η n+((b:ℝ)/a)*(5-2*η n))/5 ≤ h ∧ ρ ≤ cutoff (η n) (j n)) :
    FibreSequenceBudget T θ cutoff 1 right D base M X η j := by
  let degree := mixedIntegralVolume 2 d a b
  have degreePos : 0 < degree := by
    apply (Nat.cast_pos (α := ℝ)).mp
    change 0 < (mixedIntegralVolume 2 d a b:ℝ)
    rw [mixedIntegralVolume_cast]
    exact mixedVolume_pos vol (Nat.cast_pos.mpr ap) (Nat.cast_pos.mpr bp)
  have compare := mixedIntegralVolume_slope 2 d a b ap
  obtain ⟨ε,ep,columns⟩ := fibreRayColumns 2 (by decide) a b degree ap bp degreePos h ρ w wp e
    (Or.inr (by
      simpa only [Real.sqrt_eq_rpow, degree, compare, Nat.cast_ofNat,
        show (1+1/(2:ℝ))=3/2 by norm_num] using strict))
  obtain ⟨r,c,hr,conv⟩ := fibreGridCentreSubsequence one right base
  let I₀ n := fibreCentreSurfaceIdeal (if right then (D (r n)).b else (D (r n)).a)
  obtain ⟨s,hs,limitHom,hilb⟩ := fibreCentreHilbertLimit I₀ (fun _ => fibreCentreSurfaceHomogeneous _)
  let k := r ∘ s
  let x n := if right then (D (k n)).b else (D (k n)).a
  let I n := fibreCentreSurfaceIdeal (x n)
  have nz (n : ℕ) (i : Fin 5) : x n i ≠ 0 := by
    cases right
    · exact ((D (k n)).unitCoords i).1
    · exact ((D (k n)).unitCoords i).2
  have normalized (n : ℕ) : x n 0 = 1 := by
    cases right
    · exact (D (k n)).normalized.1
    · exact (D (k n)).normalized.2
  have rank := @fibreCurveLimitJetRank (fun n => K (k n)) (fun n => Kfield (k n)) (fun n => Kalg (k n))
    x nz normalized e (fun n => curve (k n)) (fibreCentreCoefficientIdeal I) limitHom hilb c 0
  let o n := fibreSurfaceGridRatios right (base (k n))
  have lim (i : Fin 5) : Tendsto (fun n => o n i) atTop (𝓝 (c i)) := (conv i).comp hs.tendsto_atTop
  have live := fibreTaylorGridLimitNonzero one right (base ∘ k) c lim 0
  obtain ⟨W,_,analytic⟩ := fibreCurveLimitTaylorDeterminant I o c 0 lim live
    (fun n => fibreCentreSurfaceHomogeneous (x n)) e rank w ε wp ep
  let saving := fun ℓ => fibreTaylorSaving 2 ℓ e ε w W
  have estimate : FibreTaylorAnalyticBound I o 0 w saving := by
    simpa only [saving, fibreTaylorSaving, show (2:ℕ).factorial = 2 from rfl, Nat.cast_ofNat] using analytic
  obtain ⟨R,rone,grid⟩ := fibreTaylorConjugateGridBounds T θ hA hB one right I (base ∘ k) w wp (M ∘ k)
  obtain ⟨n,_,lp,margin,select⟩ := (columns W).exists
  let A := a*n
  let B := b*n
  let ℓ := projectedBlockLength (Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))) 2 degree n
  let δ := ρ*monomialWeight 2 ℓ - ((ℓ:ℝ)*(A:ℝ)*h-saving ℓ)
  have dp : 0 < δ := sub_pos.mpr margin
  obtain ⟨C,cp,stable⟩ := grid saving estimate (a := A) (b := B) (ℓ := ℓ) lp
  have tend : Tendsto (X ∘ k) atTop atTop := large.comp (hr.comp hs).tendsto_atTop
  refine ⟨k,A,B,ℓ,ρ,saving ℓ,δ,C,hr.comp hs,lp,dp,cp,?_⟩
  filter_upwards [stable,tend.eventually (eventually_ge_atTop R)] with t bounds atScale
  have atScale' : R ≤ X (k t) := atScale
  have fit := heights (k t)
  have height : (A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5) ≤ (A:ℝ)*h := by
    have eqn : (A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5) =
        (A:ℝ)*((η (k t)+((b:ℝ)/a)*(5-2*η (k t)))/5) := by
      dsimp only [A,B]
      push_cast
      field_simp [show (a:ℝ) ≠ 0 by exact_mod_cast ap.ne']
    rw [eqn]
    exact mul_le_mul_of_nonneg_left fit.1 (Nat.cast_nonneg _)
  have finite : (ℓ:ℝ)*((A:ℝ)*(η (k t)/5)+(B:ℝ)*((5-2*η (k t))/5))-saving ℓ+δ ≤
      ρ*monomialWeight 2 ℓ := by
    have := mul_le_mul_of_nonneg_left height (Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)
    dsimp only [δ]
    linarith only [this]
  obtain ⟨rows,member,ind⟩ := select (K (k t)) (D (k t)) d (dim (k t)) (mixed (k t)) rfl
  refine ⟨rone.trans atScale',fit.2,finite,rows,member,ind,fun p α β ok ra rb => ?_⟩
  exact bounds (X (k t)) atScale' (mesh (k t)) p α β ok ra rb rows member

/-- The curve-base determinant on the low and middle windows. -/
theorem fibreCurveSequenceBudget {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) {A₀ B₀ : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A₀.det) (hB : IsUnit B₀.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (row : LowMiddleWindowRow) (right : Bool) (K : ℕ → Type)
    [Kfield : ∀ n, Field (K n)] [Kalg : ∀ n, Algebra ℂ (K n)]
    (D : ∀ n, Branch (K n)) (e : ℕ) (he : 0 < e) (d : ℕ → ℕ) (vol : 0 < mixedVolume 2 d 1 1)
    (dim : ∀ n, Algebra.trdeg ℂ (K n) = 2) (mixed : ∀ n, MixedDegrees (D n) 2 d)
    (curve : ∀ n, projectedDegree (if right then (D n).b else (D n).a) 1 e)
    (small : right = false → e ≤ 2 ∨ e = 3 ∧ row ≠ .low)
    (base : ℕ → PairedDirectionPoint A₀ B₀ roots C₀) (M : ℕ → ℕ) (X η j : ℕ → ℝ)
    (large : Tendsto X atTop atTop) (mesh : ∀ n, (X n)^(0.15605:ℝ) ≤ (M n:ℝ))
    (window : ∀ n, windowParentRowContains row (η n)) (layer : ∀ n, 0 ≤ j n) :
    FibreWindowSequenceBudget T θ row 1 right D base M X η j := by
  obtain ⟨a,b,h,ap,bp,strict,heights⟩ := fibreCurveWindowRay (D 0) d (dim 0) (mixed 0) row right e he
    (curve 0) small
  exact fibreCurveSequenceBudgetOfRay T θ hA hB one right K D e d vol dim mixed curve base M X η j large
    0.15605 (by norm_num) mesh a b ap bp h 0.0837 _ strict (fun n => heights (η n) (j n) (window n) (layer n))

end
end SquareFreeQuintic
