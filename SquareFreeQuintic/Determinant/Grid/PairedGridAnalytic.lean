/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.PairedTaylorDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix Metric
noncomputable section
open scoped Classical

/-- On each actual left direction cell the centered variables have
exactly the weights. The bound also retains z = X^(-ξ) v. -/
theorem pairedTaylorBox {r : ℕ} (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det)
    (θ : Fin 5 → ℂ) (C₀ : ℝ) (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (p base : PairedDirectionPoint A B θ C₀) (M : ℕ) (X w ξ : ℝ),
      1 ≤ X → X^w ≤ (M:ℝ) → directionGridCell M p.left = directionGridCell M base.left →
      0 ≤ p.z → p.z ≤ 1/X →
      let time : ℂ := ((X^ξ*p.z : ℝ) : ℂ)
      let center := fun i : Fin r => directionRatios A (integralDirection base.left) (idx i.succ)
      ((X^(-ξ) : ℝ) : ℂ)*time = p.z ∧ ∀ j,
        ‖pairedTaylorVariables p idx center time j‖ ≤ K*X^(-Option.elim' (1-ξ) (fun _ => w) j) := by
  obtain ⟨K,hK,distances⟩ := balancedDirectionDistances A hA C₀ hC
  refine ⟨K,hK,?_⟩
  intro p base M X w ξ hX mesh same zp top time center
  have xPos := zero_lt_one.trans_le hX
  have mPos : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos xPos w).trans_le mesh
  constructor
  · dsimp [time]
    norm_cast
    rw [← mul_assoc,← Real.rpow_add xPos,neg_add_cancel,Real.rpow_zero,one_mul]
  · intro j
    cases j with
    | none =>
      change ‖((X^ξ*p.z : ℝ) : ℂ)‖ ≤ K*X^(-(1-ξ))
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos xPos ξ).le zp)]
      calc
        _ ≤ X^ξ*(1/X) := mul_le_mul_of_nonneg_left top (Real.rpow_pos_of_pos xPos ξ).le
        _ = X^(-(1-ξ)) := by rw [show -(1-ξ)=ξ-1 by ring,Real.rpow_sub xPos,Real.rpow_one]; ring
        _ ≤ _ := le_mul_of_one_le_left (Real.rpow_pos_of_pos xPos _).le hK
    | some j =>
      let u := directionRatios A (integralDirection p.left)
      let baseU := directionRatios A (integralDirection base.left)
      change ‖u (idx j.succ)-baseU (idx j.succ)‖ ≤ K*X^(-w)
      rw [← dist_eq_norm,Real.rpow_neg xPos.le]
      have d := (distances _ _ p.leftBalance base.leftBalance).1
      apply ((dist_le_pi_dist u baseU _).trans d).trans
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
      exact (scaledCellDistance mPos _ _ same).trans (by
        rw [one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos xPos w) mesh)

/-- For fixed conjugate sections the free-chart determinant estimate
on a mesh cell has no analytic input. Box centers, samples,
mesh and X can all vary. With all five coordinates selected its
leading coefficient uses 5! w^4 (1-ξ), as in the ambient part. -/
theorem ambientGridDeterminant {r ℓ : ℕ} (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det)
    (θ : Fin 5 → ℂ) (C₀ : ℝ) (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) ℂ) (l b : ℕ)
    (degree : ∀ j m, m ∈ (P j).support → (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b)
    (w ξ : ℝ) (hw : 0 < w) (hξ : 0 ≤ ξ) (small : ξ < 1) :
    let q := 1/((r+1:ℕ):ℝ)
    let c := 1/(((r+1).factorial:ℝ)*w^r*(1-ξ))
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) →
      ∀ (base : PairedDirectionPoint A B θ C₀) (pts : Fin ℓ → PairedDirectionPoint A B θ C₀),
      (∀ i, directionGridCell M (pts i).left = directionGridCell M base.left) →
      (∀ i, 0 ≤ (pts i).z ∧ (pts i).z ≤ 1/X) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) idx (P j)).det‖ ≤
        C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*((r:ℝ)*w+(1-ξ)+2))) := by
  intro q c
  let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
  have wp (i : Option (Fin r)) : 0 < weights i := by cases i <;> simp [weights,hw,sub_pos.mpr small]
  let polys j := map (C : ℂ →+* MvPolynomial (Option (Fin r)) ℂ) (P j)
  have spec (p : Option (Fin r) → ℂ) (j) : map (eval p) (polys j) = P j := by ext m; simp [polys,coeff_map]
  let S := closedBall (0 : Option (Fin r) → ℂ) (max 1 (C₀^2))
  have compact : IsCompact S := isCompact_closedBall .. 
  obtain ⟨K,one,boxes⟩ := pairedTaylorBox A B hA θ C₀ hC idx
  obtain ⟨C,cp,estimate⟩ := pairedFreeGridDeterminant (A := A) (B := B) (θ := θ) hC idx axis
    (fun i => X (some i)) (X none) polys S compact (fun _ => K) weights (fun _ => zero_le_one.trans one)
    wp l b (fun p _ j m => by rw [spec]; exact degree j m)
  refine ⟨C,cp,?_⟩
  intro X M hX mesh base pts cells times
  let center := fun i : Fin r => directionRatios A (integralDirection base.left) (idx i.succ)
  let p : Option (Fin r) → ℂ := Option.elim' ((X^(-ξ) : ℝ) : ℂ) center
  have hp : p ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left ..))]
    intro i
    cases i with
    | none =>
      change ‖((X^(-ξ):ℝ):ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)]
      exact (Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hξ)).trans (le_max_left ..)
    | some j => exact (balancedRatioBounds hC base.leftBalance (idx j.succ)).2.trans (le_max_right ..)
  let v := fun i => ((X^ξ*(pts i).z : ℝ) : ℂ)
  have bx i := boxes (pts i) base M X w ξ hX mesh (cells i) (times i).1 (times i).2
  have bound := estimate X hX p hp pts v (fun i => by simpa [p,v] using (bx i).1)
    (fun i j => by simpa [p,v,center,weights] using (bx i).2 j)
  have ps : ∏ i, weights i = w^r*(1-ξ) := by simp [weights,Fintype.prod_option,mul_comm]
  have ss : ∑ i, weights i = (r:ℝ)*w+(1-ξ) := by simp [weights,Fintype.sum_option,add_comm]
  simpa only [spec,ps,ss,q,c,mul_assoc] using bound

end
end SquareFreeQuintic
