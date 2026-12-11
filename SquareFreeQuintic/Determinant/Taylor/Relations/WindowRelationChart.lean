/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Grid.ConjugateGridSample
public import SquareFreeQuintic.Determinant.Taylor.PairedFiltration

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial NumberField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- Data of a polynomial family of relations at one complex embedding.
The low-weight condition is imposed on every normalized coefficient limit
of the chosen family, including limits of degenerating equations. -/
structure WindowRelationChart {r : ℕ} (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ)
    (θ : 𝓞 K) (I : Fin (r+1) ↪ Fin 5) (w : Option (Fin r) → ℝ) (D : ℝ) where
  Param : Type
  center : Fin r → MvPolynomial Param ℂ
  scale : MvPolynomial Param ℂ
  relation : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial Param ℂ)
  params : Set (Param → ℂ)
  compact : IsCompact params
  radius : Option (Fin r) → ℝ
  positive : ∀ i, 0 < radius i
  balance : ℝ
  one_le_balance : 1 ≤ balance
  leftDegree : ℕ
  rightDegree : ℕ
  degree : ∀ p ∈ params, bidegree (map (eval p) relation) leftDegree rightDegree
  survives : ∀ z ∈ pairedRelationLimits
    (pairedTaylorPolynomial (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))) center scale relation) params,
    ∃ m, Finsupp.weight w m ≤ D ∧ z m ≠ 0

/-- A common parameter for all rows of one minor. The chart uses the
conjugate ratios of the supplied integral representatives and a single
specialized nonzero relation for the whole sample. -/
def windowRelationSample {r ℓ : ℕ} {T : IntegralEmbeddingChart K 5} {σ : gridCoefficientField K →+* ℂ}
    {θ : 𝓞 K} {I : Fin (r+1) ↪ Fin 5} {w : Option (Fin r) → ℝ} {D : ℝ}
    (G : WindowRelationChart T σ θ I w D) (l b : Fin 5) (X ξ : ℝ) (α β : Fin ℓ → 𝓞 K) : Prop :=
  let U := conjugateIntegralChart T σ
  let A := integralGridMatrix U l
  let B := integralGridMatrix U b
  let roots := fun k => σ (gridFieldEmbeddings T k (θ:K))
  let F := pairedTaylorPolynomial (roots ∘ I) G.center G.scale G.relation
  ∃ p ∈ G.params, eval p G.scale = ((X^(-ξ):ℝ):ℂ) ∧ map (eval p) F ≠ 0 ∧
    ∃ (pts : Fin ℓ → PairedDirectionPoint A B roots G.balance) (v : Fin ℓ → ℂ),
      (∀ i, directionRatios A (integralDirection (pts i).left) = gridConjugateRatio T σ (α i)) ∧
      (∀ i, directionRatios B (integralDirection (pts i).right) = gridConjugateRatio T σ (β i)) ∧
      (∀ i, eval p G.scale*v i = (pts i).z) ∧
      (∀ i j, ‖pairedTaylorVariables (pts i) I (fun k => eval p (G.center k)) (v i) j‖ ≤ G.radius j*X^(-w j)) ∧
      ∀ i, pairedTaylorValue (pts i) I (map (eval p) G.relation) = 0

/-- Exponent saved by the filtration and the low-rank Taylor estimate on
the actual number of lifted columns. -/
def pairedWindowSaving {r : ℕ} (k ℓ order : ℕ) (ξ D : ℝ) (w : Option (Fin r) → ℝ) : ℝ :=
  let q := 1/(r:ℝ)
  let c := (k:ℝ)*(D/((r.factorial:ℝ)*∏ i, w i))
  ξ*(order:ℝ)+((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*((∑ i, w i)+2))

/-- The real determinant estimate for the normalized conjugates of actual
integral representatives. Its constant is uniform in the chosen columns,
the complex embedding, all points, the scale and the specialization. -/
theorem conjugateWindowRelationBound {r A B ℓ : ℕ} (hr : 0 < r) (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l b : Fin 5) (I : Fin (r+1) ↪ Fin 5)
    (axis : I 0 = 0) (j : Fin (r+1)) (distinct : 0 ≠ j) (D : ℝ) (hD : 0 < D)
    (w : Option (Fin r) → ℝ) (hw : ∀ i, 0 < w i) (k : ℕ) (hk : 0 < k)
    (charts : ∀ σ : gridCoefficientField K →+* ℂ, WindowRelationChart T σ θ I w D) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X ξ : ℝ, 1 ≤ X → ∀ (α β : Fin ℓ → 𝓞 K)
      (e : Fin ℓ → FilteredSectionIndex (r+1) A B), (∀ i, e i ∈ filteredSectionMenu (r+1) A B) →
      ∀ (u v : Fin k → Fin (k-1) → Fin 5) (label : Fin ℓ → Fin k) (σ : gridCoefficientField K →+* ℂ),
      windowRelationSample (charts σ) l b X ξ α β →
      ‖(conjugateFilteredMatrix T θ σ I 0 j e (u ∘ label) (v ∘ label) α β).det‖ ≤
        C₀*X^(-pairedWindowSaving k ℓ (∑ t, (e t).1.val) ξ D w) := by
  classical
  let Menu := Fin ℓ → ↥(filteredSectionMenu (r+1) A B)
  let Bound (σ : gridCoefficientField K →+* ℂ) (es : Menu) (E : ℝ) := ∀ X ξ : ℝ, 1 ≤ X →
    ∀ (α β : Fin ℓ → 𝓞 K) (u v : Fin k → Fin (k-1) → Fin 5) (label : Fin ℓ → Fin k),
    windowRelationSample (charts σ) l b X ξ α β →
    ‖(conjugateFilteredMatrix T θ σ I 0 j (fun t => (es t).val) (u ∘ label) (v ∘ label) α β).det‖ ≤
      E*X^(-pairedWindowSaving k ℓ (∑ t, (es t).val.1.val) ξ D w)
  have individual (a : (gridCoefficientField K →+* ℂ) × Menu) : ∃ E : ℝ, 0 < E ∧ Bound a.1 a.2 E := by
    let σ := a.1
    let e := fun i => (a.2 i).val
    let G := charts σ
    let U := conjugateIntegralChart T σ
    let roots := fun i => σ (gridFieldEmbeddings T i (θ:K))
    let lift := MvPolynomial.map (σ := Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial.C : ℂ →+* MvPolynomial G.Param ℂ)
    have undo (p : G.Param → ℂ) (P : BiPoly (r+1)) : map (eval p) (lift P) = P := by
      ext m
      simp [lift,coeff_map]
    have deg (p : G.Param → ℂ) (i : Fin ℓ) : bidegree (map (eval p)
        ((lift (pairedBoundarySection (roots ∘ I) 0 j))^(e i).1.val*lift (filteredSectionMonomial (e i)))) A B := by
      rw [map_mul,map_pow,undo,undo]
      exact filteredSectionDegree _ _ _ _ (a.2 i).property
    have diff : roots (I 0) ≠ roots (I j) := fun h => distinct (I.injective (gridConjugateRootsInjective T θ model σ h))
    obtain ⟨E,ep,upper⟩ := pairedFilteredRelationBound (A := integralGridMatrix U l) (B := integralGridMatrix U b)
      (θ := roots) G.one_le_balance hr I axis j diff (fun i => (e i).1.val) G.center G.scale
      (fun i => lift (filteredSectionMonomial (e i))) G.relation G.params G.compact G.radius w G.positive hw
      A B G.leftDegree G.rightDegree G.degree D hD k hk (fun p _ => deg p) G.survives
    refine ⟨E,ep,?_⟩
    rintro X ξ hx α β u v label ⟨p,hp,scale,nz,pts,time,la,rb,inc,box,zeros⟩
    have bound := upper X ξ hx p hp scale nz pts time inc box zeros u v label
    let L := pairedBoundarySection (roots ∘ I) 0 j
    let col t := map (eval p) ((lift L)^(e t).1.val*lift (filteredSectionMonomial (e t)))
    have restore t : col t = L^(e t).1.val*filteredSectionMonomial (e t) := by
      simp only [col,map_mul,map_pow,undo]
    have matrix : (Matrix.of fun i t => gridCoordinateMonomial (pts i) (u (label t)) (v (label t))*
        pairedTaylorValue (pts i) I (col t)) =
        conjugateFilteredMatrix T θ σ I 0 j e (u ∘ label) (v ∘ label) α β := by
      ext i t
      simp only [Matrix.of_apply,gridCoordinateMonomial,pairedTaylorValue,restore,conjugateFilteredMatrix]
      rw [la i,rb i]
      rfl
    change ‖(Matrix.of fun i t => gridCoordinateMonomial (pts i) (u (label t)) (v (label t))*
        pairedTaylorValue (pts i) I (col t)).det‖ ≤ _ at bound
    rw [matrix] at bound
    have exponent (a b d : ℝ) : -(a*b+d) = -a*b-d := by ring
    simpa only [pairedWindowSaving,exponent] using bound
  choose E ep estimates using individual
  let total := ∑ a, E a
  have sumPos : 0 ≤ total := sum_nonneg fun i _ => (ep i).le
  refine ⟨1+total,by positivity,?_⟩
  intro X ξ hx α β e menu u v label σ sample
  let a : (gridCoefficientField K →+* ℂ) × Menu := (σ,fun t => ⟨e t,menu t⟩)
  have size : E a ≤ total := single_le_sum (fun i _ => (ep i).le) (mem_univ a)
  exact (estimates a X ξ hx α β u v label sample).trans
    (mul_le_mul_of_nonneg_right (by linarith : E a ≤ 1+total) (Real.rpow_nonneg (zero_le_one.trans hx) _))

end
end SquareFreeQuintic
