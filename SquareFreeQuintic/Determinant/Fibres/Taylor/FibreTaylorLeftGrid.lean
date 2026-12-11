/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorDeterminant
public import SquareFreeQuintic.Determinant.Grid.PairedGridAnalytic

/-! The archimedean estimate on the original section columns over a left surface base. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix Metric MvPolynomial OAI.QuarticPowerFree
open scoped Topology Classical
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Option (Fin 4)

/-- Restore the row denominators for bihomogeneous columns on the left chart. -/
theorem fibreTaylorLeftGridDeterminant {A B : Matrix (Fin 5) (Fin 5) ℂ} (hA : IsUnit A.det)
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (I : ℕ → Ideal A₅)
    (base : ℕ → PairedDirectionPoint A B θ C₀) (w : ℝ) (saving : ℕ → ℝ)
    (estimate : FibreTaylorAnalyticBound I (fun n => directionRatios A (integralDirection (base n).left)) 0 w saving) :
    ∀ {a b ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ),
      (∀ j s, s ∈ (P j).support → (∑ i, s (.inl i)) = a ∧ (∑ i, s (.inr i)) = b) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (X : ℝ) (M : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) → ∀ pts : Fin ℓ → PairedDirectionPoint A B θ C₀,
        (∀ k, directionGridCell M (pts k).left = directionGridCell M (base n).left) →
        (∀ k, 0 ≤ (pts k).z ∧ (pts k).z ≤ 1/X) →
        (∀ k F, F ∈ I n → eval (directionRatios A (integralDirection (pts k).left)) F = 0) →
        ‖(Matrix.of fun k j => pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j)).det‖ ≤ C*X^(-saving ℓ) := by
  let o n := directionRatios A (integralDirection (base n).left)
  let idx := Function.Embedding.refl (Fin 5)
  obtain ⟨R,hR,box⟩ := pairedTaylorBox A B hA θ C₀ hC idx
  have pivot (p : PairedDirectionPoint A B θ C₀) : directionRatios A (integralDirection p.left) 0 = 1 := by
    have hp : 0 < 1/C₀ := one_div_pos.mpr (zero_lt_one.trans_le hC)
    exact div_self (norm_pos_iff.mp (hp.trans_le (p.leftBalance.conjugate 0).1))
  intro a b ℓ P degree
  let S := closedBall (0 : V → ℂ) (max 1 (C₀^2))
  let lift := MvPolynomial.map (σ := Fin 5 ⊕ Fin 5) (C : ℂ →+* MvPolynomial V ℂ)
  have restore (p : V → ℂ) (j) : map (eval p) (lift (P j)) = P j := by
    ext s
    simp [lift,coeff_map]
  obtain ⟨H,K,hH,hK,model⟩ := pairedGridTaylorMatrix (A := A) (B := B) (θ := θ) hC idx rfl
    (fun j => X (some j)) (1 : MvPolynomial V ℂ) (fun j => lift (P j)) S (isCompact_closedBall ..)
    (fun _ => R) a b (fun p _ j s => by rw [restore]; exact degree j s)
  obtain ⟨C,hC',tail⟩ := estimate ℓ (fun _ => R) (fun _ => zero_lt_one.trans_le hR) H hH
  refine ⟨K^ℓ*C,by positivity,tail.mono (fun n large => ?_)⟩
  intro X M hX mesh pts sameCell times points
  let p : V → ℂ := Option.elim' 1 (fun j => o n j.succ)
  have pS : p ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left ..))]
    intro v
    cases v with
    | none => exact norm_one.trans_le (le_max_left ..)
    | some j =>
      exact (balancedRatioBounds hC (base n).leftBalance j.succ).2.trans (le_max_right ..)
  obtain ⟨G,columns,rows⟩ := model p pS
  let t (k : Fin ℓ) : ℂ := (pts k).z
  let x (k : Fin ℓ) := directionRatios A (integralDirection (pts k).left)
  let z (k : Fin ℓ) := fibreTaylorVariables (o n) (x k) 0 (t k)
  have chartEq (k) : z k = pairedTaylorVariables (pts k) idx (fun j => eval p (MvPolynomial.X (some j))) (t k) := by
    funext v
    cases v with
    | none => rfl
    | some j => simp [z,fibreTaylorVariables,pairedTaylorVariables,p,idx,o,x,pivot]
  obtain ⟨row,rowBound,entries⟩ := rows pts t (by intro k; simp [t])
  have eqn (k j) : pairedTaylorValue (pts k) idx (P j) = row k*∑' s, taylorTerm (G j) (z k) s := by
    rw [chartEq]
    simpa only [restore] using entries k j
  have inside (k v) : ‖z k v‖ ≤ R*X^(-Option.elim' 1 (fun _ : Fin 4 => w) v) := by
    have cell := (box (pts k) (base n) M X w 0 hX mesh (sameCell k) (times k).1 (times k).2).2 v
    rw [chartEq]
    simpa [p,idx,o,t] using cell
  have nonzero (k) : x k 0 ≠ 0 := by simp [x,pivot]
  have analytic := large X hX G columns t x nonzero points inside
  have restoreRows := determinantOfScaledRows (Matrix.of fun k j => pairedTaylorValue (pts k) idx (P j))
    (Matrix.of fun k j => ∑' s, taylorTerm (G j) (z k) s) row K rowBound eqn
  rw [mul_assoc]
  exact restoreRows.trans (mul_le_mul_of_nonneg_left analytic (pow_nonneg hK.le _))


/-- The archimedean determinant bound applies to fixed
bihomogeneous columns on moving prime-side surface
cells after restoring the common row denominators. -/
theorem fibreCentreLimitLeftGridDeterminant {A B : Matrix (Fin 5) (Fin 5) ℂ} (hA : IsUnit A.det)
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (I : ℕ → Ideal A₅)
    (base : ℕ → PairedDirectionPoint A B θ C₀) (c : Fin 5 → ℂ)
    (lim : ∀ j, Tendsto (fun n => directionRatios A (integralDirection (base n).left) j) atTop (𝓝 (c j)))
    (unit : ∀ j, c j ≠ 0) (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n)
    {Q : MvPolynomial FibreCentrePluckerIndex ℂ} {e : ℕ} {m : Fin 5 → Fin 2 → ℕ}
    (dim : affineDimension (fibreCentreCoefficientIdeal I) = 3)
    (bound : fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q e m) (w : ℝ) (hw : 0 < w) :
    ∃ mo : ℕ, mo ≤ e ∧ (e < ∑ j, ∑ a, m a j → mo ≤ e-1) ∧ ∀ ε : ℝ, 0 < ε →
      let d := ((mo:ℝ)+ε)/(6*w^2)
      ∃ W : ℝ, 0 ≤ W ∧ ∀ {a b ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ),
        (∀ j s, s ∈ (P j).support → (∑ i, s (.inl i)) = a ∧ (∑ i, s (.inr i)) = b) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ∀ (X : ℝ) (M : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) → ∀ pts : Fin ℓ → PairedDirectionPoint A B θ C₀,
          (∀ k, directionGridCell M (pts k).left = directionGridCell M (base n).left) →
          (∀ k, 0 ≤ (pts k).z ∧ (pts k).z ≤ 1/X) →
          (∀ k F, F ∈ I n → eval (directionRatios A (integralDirection (pts k).left)) F = 0) →
          ‖(Matrix.of fun k j => pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j)).det‖ ≤
            C*X^(-((d⁻¹)^(1/3:ℝ)*(ℓ:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(ℓ:ℝ)*(W+2))) := by
  obtain ⟨mo,hm,strict,det⟩ := fibreCentreLimitTaylorDeterminant I _ c 0 lim unit hom dim bound w hw
  refine ⟨mo,hm,strict,fun ε hε => ?_⟩
  intro d
  obtain ⟨W,hW,estimate⟩ := det ε hε
  exact ⟨W,hW,fibreTaylorLeftGridDeterminant hA hC I base w _ estimate⟩

end
end SquareFreeQuintic
