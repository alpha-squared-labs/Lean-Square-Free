/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorLeftGrid
public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorRightGrid
public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorConjugates

/-! Transfer from a projected base to the original paired cells in all embeddings. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Both projections use the same ordered conjugate coordinates. -/
def fibreSurfaceGridRatios {A B : Matrix (Fin 5) (Fin 5) ℂ} {roots : Fin 5 → ℂ} {C₀ : ℝ}
    (right : Bool) (p : PairedDirectionPoint A B roots C₀) : Fin 5 → ℂ :=
  if right then directionRatios B (integralDirection p.right) else directionRatios A (integralDirection p.left)

/-- The actual sample conditions for the base ideal on one paired cell. -/
def fibreSurfaceGridPoint {A B : Matrix (Fin 5) (Fin 5) ℂ} {roots : Fin 5 → ℂ} {C₀ : ℝ}
    (right : Bool) (I : Ideal A₅) (base : PairedDirectionPoint A B roots C₀) (M : ℕ) (X : ℝ)
    (p : PairedDirectionPoint A B roots C₀) : Prop :=
  directionGridCell M p.left = directionGridCell M base.left ∧
    directionGridCell M p.right = directionGridCell M base.right ∧
    (0 ≤ p.z ∧ p.z ≤ 1/X) ∧ ∀ P ∈ I, eval (fibreSurfaceGridRatios right p) P = 0

/-- The exponent saved by at a fixed column length. -/
def fibreSurfaceTaylorSaving (ℓ mo : ℕ) (ε w W : ℝ) : ℝ :=
  let d := ((mo:ℝ)+ε)/(6*w^2)
  (d⁻¹)^(1/3:ℝ)*(ℓ:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(ℓ:ℝ)*(W+2)

private theorem fibreSurfaceTaylorSaving_mono (ℓ : ℕ) {mo cap : ℕ} (le : mo ≤ cap)
    {ε w : ℝ} (ep : 0 < ε) (wp : 0 < w) (W : ℝ) :
    fibreSurfaceTaylorSaving ℓ cap ε w W ≤ fibreSurfaceTaylorSaving ℓ mo ε w W := by
  have h : 0 < ((mo:ℝ)+ε)/(6*w^2) := by positivity
  have hle : ((mo:ℝ)+ε)/(6*w^2) ≤ ((cap:ℝ)+ε)/(6*w^2) :=
    div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr le) _) (by positivity)
  have powers := Real.rpow_le_rpow (inv_nonneg.mpr (h.le.trans hle)) (inv_anti₀ h hle) (by norm_num : (0:ℝ) ≤ 1/3)
  exact sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right powers (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (by norm_num)) _

/-- A limit of balanced direction ratios stays in the same coordinate torus. -/
theorem fibreTaylorGridLimitNonzero {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀) (right : Bool)
    (base : ℕ → PairedDirectionPoint A B roots C₀) (c : Fin 5 → ℂ)
    (lim : ∀ j, Tendsto (fun n => fibreSurfaceGridRatios right (base n) j) atTop (𝓝 (c j))) :
    ∀ j, c j ≠ 0 := by
  intro j
  have bound (n : ℕ) : 1/C₀^2 ≤ ‖fibreSurfaceGridRatios right (base n) j‖ := by
    cases right
    · exact (balancedRatioBounds one (base n).leftBalance j).1
    · exact (balancedRatioBounds one (base n).rightBalance j).1
  have lower := ge_of_tendsto (lim j).norm (Eventually.of_forall bound)
  exact norm_pos_iff.mp ((by positivity : 0 < 1/C₀^2).trans_le lower)

private theorem fibreTaylorReferenceGridBounds {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (right : Bool) (I : ℕ → Ideal A₅) (base : ℕ → PairedDirectionPoint A B roots C₀) (w : ℝ) (hw : 0 < w) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ saving : ℕ → ℝ,
      FibreTaylorAnalyticBound I (fun n => fibreSurfaceGridRatios right (base n)) 0 w saving →
      ∀ {a b ℓ : ℕ} (P : Fin ℓ → BiPoly 5), (∀ j, bidegree (P j) a b) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : ℝ) (M : ℕ), R ≤ X → X^w ≤ (M:ℝ) →
          ∀ p : Fin ℓ → PairedDirectionPoint A B roots C₀,
          (∀ i, fibreSurfaceGridPoint right (I n) (base n) M X (p i)) →
          ‖(Matrix.of fun i j => pairedTaylorValue (p i) (Function.Embedding.refl _) (P j)).det‖ ≤
            C*X^(-saving ℓ) := by
  cases right
  · refine ⟨1,le_rfl,?_⟩
    intro saving estimate a b ℓ P degree
    obtain ⟨C,cp,tail⟩ := fibreTaylorLeftGridDeterminant hA one I base w saving estimate P degree
    refine ⟨C,cp,tail.mono (fun n hn X M oneX mesh p rows => ?_)⟩
    exact hn X M oneX mesh p (fun i => (rows i).1) (fun i => (rows i).2.2.1) (fun i => (rows i).2.2.2)
  · obtain ⟨R,rone,grid⟩ := fibreTaylorRightGridDeterminant hA hB one I base w hw
    refine ⟨R,rone,?_⟩
    intro saving estimate a b ℓ P _
    obtain ⟨C,cp,tail⟩ := grid saving estimate P
    refine ⟨C,cp,tail.mono (fun n hn X M large mesh p rows => ?_)⟩
    exact hn X M large mesh p (fun i => (rows i).1) (fun i => (rows i).2.1)
      (fun i => (rows i).2.2.1) (fun i => (rows i).2.2.2)

/-- A common bound on all conjugates of the normalized original section matrix. -/
abbrev FibreTaylorGridBound {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {roots : Fin 5 → ℂ} {C₀ : ℝ} (right : Bool) (I : ℕ → Ideal A₅)
    (base : ℕ → PairedDirectionPoint A B roots C₀) (w : ℝ) (M : ℕ → ℕ) (R : ℝ) (saving : ℕ → ℝ) : Prop :=
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  ∀ {a b ℓ : ℕ}, 0 < ℓ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : ℝ, R ≤ X → X^w ≤ (M n:ℝ) →
    ∀ (p : Fin ℓ → PairedDirectionPoint A B roots C₀) (α β : Fin ℓ → 𝓞 K),
    (∀ i, fibreSurfaceGridPoint right (I n) (base n) (M n) X (p i)) →
    (∀ i, directionRatios A (integralDirection (p i).left) = gridConjugateRatio T ref (α i)) →
    (∀ i, directionRatios B (integralDirection (p i).right) = gridConjugateRatio T ref (β i)) →
    ∀ (rows : Fin ℓ → FilteredSectionIndex 5 a b), (∀ j, rows j ∈ filteredSectionMenu 5 a b) →
    ∀ σ : gridCoefficientField K →+* ℂ,
    ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows
      (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
      C*X^(-saving ℓ)

/-- Both chart estimates transfer to all embeddings of the original
columns, with the same saving and a single tail for the entire finite menu. -/
theorem fibreTaylorConjugateGridBounds {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (right : Bool) (I : ℕ → Ideal A₅) (base : ℕ → PairedDirectionPoint A B roots C₀)
    (w : ℝ) (hw : 0 < w) (M : ℕ → ℕ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ saving : ℕ → ℝ,
      FibreTaylorAnalyticBound I (fun n => fibreSurfaceGridRatios right (base n)) 0 w saving →
      FibreTaylorGridBound T θ right I base w M R saving := by
  obtain ⟨R,rone,estimate⟩ := fibreTaylorReferenceGridBounds hA hB one right I base w hw
  refine ⟨R,rone,?_⟩
  intro saving analytic
  dsimp only [FibreTaylorGridBound]
  intro a b ℓ positive
  let inside n X p := R ≤ X ∧ X^w ≤ (M n:ℝ) ∧ fibreSurfaceGridPoint right (I n) (base n) (M n) X p
  obtain ⟨C,cp,tail⟩ := fibreTaylorConjugateBounds (a := a) (b := b) (ℓ := ℓ) one T θ
    (saving ℓ) inside (fun P degree => by
      obtain ⟨C,cp,tail⟩ := estimate saving analytic P degree
      refine ⟨C,cp,tail.mono (fun n hn X p _ ok => ?_)⟩
      let j : Fin ℓ := ⟨0,positive⟩
      exact hn X (M n) (ok j).1 (ok j).2.1 p (fun i => (ok i).2.2))
  refine ⟨C,cp,tail.mono (fun n hn X large mesh p α β rows => ?_)⟩
  exact hn X p α β (rone.trans large) (fun i => ⟨large,mesh,rows i⟩)

/-- In either surface-base case the estimates in all embeddings hold on
the same moving sequence. The common linear loss precedes the bidegree,
column length, menu and actual rows. -/
theorem fibreSurfaceConjugateGridBounds {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) {roots : Fin 5 → ℂ} {C₀ : ℝ} (one : 1 ≤ C₀)
    (right : Bool) (I : ℕ → Ideal A₅) (base : ℕ → PairedDirectionPoint A B roots C₀)
    (c : Fin 5 → ℂ) (lim : ∀ j, Tendsto (fun n => fibreSurfaceGridRatios right (base n) j) atTop (𝓝 (c j)))
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n)
    {Q : MvPolynomial FibreCentrePluckerIndex ℂ} {e : ℕ} {m : Fin 5 → Fin 2 → ℕ}
    (dim : affineDimension (fibreCentreCoefficientIdeal I) = 3)
    (centre : fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q e m)
    (w : ℝ) (hw : 0 < w) (M : ℕ → ℕ) :
    let cap := if e < ∑ j, ∑ i, m i j then e-1 else e
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ W : ℝ, 0 ≤ W ∧
      ∀ {a b ℓ : ℕ}, 0 < ℓ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ X : ℝ, R ≤ X → X^w ≤ (M n:ℝ) →
        ∀ (p : Fin ℓ → PairedDirectionPoint A B roots C₀) (α β : Fin ℓ → 𝓞 K),
        (∀ i, fibreSurfaceGridPoint right (I n) (base n) (M n) X (p i)) →
        (∀ i, directionRatios A (integralDirection (p i).left) = gridConjugateRatio T ref (α i)) →
        (∀ i, directionRatios B (integralDirection (p i).right) = gridConjugateRatio T ref (β i)) →
        ∀ (rows : Fin ℓ → FilteredSectionIndex 5 a b), (∀ j, rows j ∈ filteredSectionMenu 5 a b) →
        ∀ σ : gridCoefficientField K →+* ℂ,
        ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows
          (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
          C*X^(-fibreSurfaceTaylorSaving ℓ cap ε w W) := by
  intro cap ref
  obtain ⟨R,rone,grid⟩ := fibreTaylorConjugateGridBounds T θ hA hB one right I base w hw M
  let o n := fibreSurfaceGridRatios right (base n)
  obtain ⟨mo,le,sharp,estimate⟩ := fibreCentreLimitTaylorDeterminant I o c 0 lim
    (fibreTaylorGridLimitNonzero one right base c lim) hom dim centre w hw
  have small : mo ≤ cap := by
    dsimp only [cap]
    split
    · exact sharp ‹_›
    · exact le
  refine ⟨R,rone,fun ε ep => ?_⟩
  obtain ⟨W,wn,bound⟩ := estimate ε ep
  refine ⟨W,wn,grid (fun ℓ => fibreSurfaceTaylorSaving ℓ cap ε w W) ?_⟩
  intro ℓ R' pos H hn
  obtain ⟨C,cp,stable⟩ := bound ℓ R' pos H hn
  refine ⟨C,cp,stable.mono (fun n atN X oneX G columns t x nz points inside => ?_)⟩
  exact (atN X oneX G columns t x nz points inside).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le oneX
      (neg_le_neg (fibreSurfaceTaylorSaving_mono ℓ small ep hw W))) cp.le)

end
end SquareFreeQuintic
