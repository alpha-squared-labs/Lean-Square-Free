/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowRelationChart
public import SquareFreeQuintic.Determinant.Taylor.Relations.PairedTaylorNonzero
public import SquareFreeQuintic.Determinant.Grid.PairedGridAnalytic

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial NumberField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Construct an entire embedded relation sample from a common mesh cell of
balanced integral representatives. The remaining specialization requirements
are the center, scale and a relation outside the ambient incidence ideal. -/
theorem windowRelationSampleOfCell {K : Type} [Field K] [NumberField K] {r : ℕ}
    (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) (B : ℝ) (hB : 0 < B)
    (l b : Fin 5) (I : Fin (r+1) ↪ Fin 5) (j : Fin (r+1)) :
    ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ (θ : 𝓞 K) (μ : ℕ) (D w ξ X : ℝ) (M : ℕ),
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    let roots := fun k => σ (gridFieldEmbeddings T k (θ:K))
    ∀ (G : WindowRelationChart T σ θ I weights D), G.balance = C → (∀ i, R ≤ G.radius i) →
      1 ≤ X → X^w ≤ (M:ℝ) → ∀ {ℓ : ℕ} (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K)
      (n₀ : ℕ) (α₀ β₀ : 𝓞 K), integralGridAxis T α₀ = l → integralGridAxis T β₀ = b →
      2*‖roots 0‖ < n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      (∀ i, integralGridAxis T (α i) = l ∧ integralGridAxis T (β i) = b) →
      (∀ i, 2*‖roots 0‖ < n i ∧ X ≤ n i ∧ balancedIntegralInput T θ μ B (n i,α i,β i)) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) l) = directionGridCell M (integralGridDirection T α₀ l)) →
      ∀ p ∈ G.params, eval p G.scale = ((X^(-ξ):ℝ):ℂ) →
      (∀ i, eval p (G.center i) = gridConjugateRatio T σ α₀ (I i.succ)) →
      roots (I j) ≠ roots (I 0) → map (eval p) G.relation ∉ ambientIdeal roots I →
      (∀ i, eval (Sum.elim (gridConjugateRatio T σ (α i) ∘ I) (gridConjugateRatio T σ (β i) ∘ I))
        (map (eval p) G.relation) = 0) → windowRelationSample G l b X ξ α β := by
  let U := conjugateIntegralChart T σ
  let A := integralGridMatrix U l
  let V := integralGridMatrix U b
  obtain ⟨C,hC,make⟩ := conjugateGridSample T σ B hB
  -- The Lipschitz bound depends on the fixed matrix, axes and balance, but not the roots.
  obtain ⟨R,hR,distances⟩ := balancedDirectionDistances A (integralGridMatrixUnit U l) C hC
  refine ⟨C,R,hC,hR,?_⟩
  intro θ μ D w ξ X M weights roots G matchC radius hx mesh ℓ n α β n₀ α₀ β₀ ax₀ bx₀ h₀ bal₀ axes inputs cell p hp scale center distinct outside zeros
  have make' (t : ℕ) (a c : 𝓞 K) (la : integralGridAxis T a = l) (rb : integralGridAxis T c = b)
      (big : 2*‖roots 0‖ < t) (bal : balancedIntegralInput T θ μ B (t,a,c)) :
      ∃ q : PairedDirectionPoint A V roots G.balance, q.z = 1/(t:ℝ) ∧ q.left = integralGridDirection T a l ∧
        directionRatios A (integralDirection q.left) = gridConjugateRatio T σ a ∧
        directionRatios V (integralDirection q.right) = gridConjugateRatio T σ c := by
    rw [matchC]
    obtain ⟨q,time,left,_,rat,rat'⟩ := make θ μ t a c l b la rb big bal
    exact ⟨q,time,left,rat,rat'⟩
  obtain ⟨base,_,baseLeft,baseRat,_⟩ := make' n₀ α₀ β₀ ax₀ bx₀ h₀ bal₀
  choose pts z left ra rb using fun i => make' (n i) (α i) (β i) (axes i).1 (axes i).2 (inputs i).1 (inputs i).2.2
  let time i : ℂ := ((X^ξ*(pts i).z:ℝ):ℂ)
  have xp := zero_lt_one.trans_le hx
  have mp : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos xp w).trans_le mesh
  have sc : eval p G.scale ≠ 0 := by rw [scale]; exact_mod_cast (Real.rpow_pos_of_pos xp (-ξ)).ne'
  have nz := pairedTaylorRelationNonzero roots I j distinct G.center G.scale G.relation p sc (G.degree p hp) outside
  refine ⟨p,hp,scale,nz,pts,time,ra,rb,?_,?_,?_⟩
  · intro i
    rw [scale]
    change ((X^(-ξ):ℝ):ℂ)*((X^ξ*(pts i).z:ℝ):ℂ) = _
    norm_cast
    rw [← mul_assoc,← Real.rpow_add xp,neg_add_cancel,Real.rpow_zero,one_mul]
  · intro i j
    cases j with
    | none =>
      change ‖((X^ξ*(pts i).z:ℝ):ℂ)‖ ≤ G.radius none*X^(-(1-ξ))
      rw [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      have le := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le xp (inputs i).2.1) (Real.rpow_nonneg xp.le ξ)
      rw [show -(1-ξ)=ξ-1 by ring,Real.rpow_sub xp,Real.rpow_one]
      exact le.trans (by rw [mul_one_div]; exact le_mul_of_one_le_left (by positivity) (hR.trans (radius none)))
    | some j =>
      change ‖directionRatios A (integralDirection (pts i).left) (I j.succ) - eval p (G.center j)‖ ≤ _
      rw [center,← baseRat,← dist_eq_norm]
      have pointBound : BalancedDirection A C (pts i).left := by rw [← matchC]; exact (pts i).leftBalance
      have baseBound : BalancedDirection A C base.left := by rw [← matchC]; exact base.leftBalance
      have near := (distances _ _ pointBound baseBound).1
      have small := scaledCellDistance mp _ _ (show directionGridCell M (pts i).left = directionGridCell M base.left by
        rw [left,baseLeft,cell])
      have inv : 1/(M:ℝ) ≤ X^(-w) := by rw [one_div,Real.rpow_neg xp.le]; exact inv_anti₀ (Real.rpow_pos_of_pos xp w) mesh
      exact ((dist_le_pi_dist _ _ (I j.succ)).trans near).trans
        (mul_le_mul (radius _) (small.trans inv) dist_nonneg (zero_le_one.trans (hR.trans (radius _))))
  · intro i
    unfold pairedTaylorValue
    rw [ra i,rb i]
    exact zeros i

end
end SquareFreeQuintic
