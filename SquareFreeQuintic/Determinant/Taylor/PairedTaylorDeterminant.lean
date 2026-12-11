/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.PairedTaylor
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetFamilyDeterminant

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix
noncomputable section
open scoped Classical

/-- The variables in a centered paired chart consist of the scaled time
and the selected conjugate direction offsets. -/
def pairedTaylorVariables {r : ℕ} {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C₀ : ℝ}
    (p : PairedDirectionPoint A B θ C₀) (idx : Fin (r+1) ↪ Fin 5) (center : Fin r → ℂ) (time : ℂ) :
    Option (Fin r) → ℂ :=
  Option.elim' time (fun j => directionRatios A (integralDirection p.left) (idx j.succ)-center j)

/-- The matrix entry in the original normalized conjugate coordinates,
before the common row denominator has been cleared. -/
def pairedTaylorValue {r : ℕ} {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C₀ : ℝ}
    (p : PairedDirectionPoint A B θ C₀) (idx : Fin (r+1) ↪ Fin 5)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) ℂ) : ℂ :=
  eval (Sum.elim (directionRatios A (integralDirection p.left) ∘ idx)
    (directionRatios B (integralDirection p.right) ∘ idx)) P

/-- For compact polynomial parameters, all normalized section rows on the
actual balanced grid share a coefficient-mass bound and a row multiplier
bound. Both are fixed before the scale and the choice of points. -/
theorem pairedGridTaylorMatrix {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : Option (Fin r) → ℝ) (l b : ℕ)
    (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b) :
    ∃ H K : ℝ, 0 ≤ H ∧ 0 < K ∧ ∀ p ∈ S, ∃ G : Fin ℓ → MvPowerSeries (Option (Fin r)) ℂ,
      (∀ j, Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H) ∧
      ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀) (v : Fin ℓ → ℂ),
        (∀ i, eval p s*v i = (pts i).z) →
        ∃ row : Fin ℓ → ℂ, (∀ i, ‖row i‖ ≤ K) ∧ ∀ i j,
          pairedTaylorValue (pts i) idx (map (eval p) (P j)) = row i*
            ∑' m, taylorTerm (G j) (pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)) m := by
  let pol j := pairedTaylorPolynomial (θ ∘ idx) center s (P j)
  choose H nn bound using fun j => polynomialTaylorFamily (pol j) S compact R
  let d := (1/2:ℝ)*(1/C₀^2)^(2*(r+1))
  have dp : 0 < d := by dsimp [d]; positivity
  refine ⟨∑ j, H j,(d^b)⁻¹,sum_nonneg (fun j _ => nn j),inv_pos.mpr (pow_pos dp _),?_⟩
  intro p hp
  let G (j : Fin ℓ) : MvPowerSeries (Option (Fin r)) ℂ := (map (eval p) (pol j) : MvPolynomial _ ℂ)
  refine ⟨G,fun j => ⟨(bound j p hp).1,(bound j p hp).2.1.trans (single_le_sum (fun j _ => nn j) (mem_univ j))⟩,?_⟩
  intro pts v time
  let u i := directionRatios A (integralDirection (pts i).left) ∘ idx
  let den i := (1-θ 0*((pts i).z:ℂ))*∏ j, (u i j)^2
  have rep i j := pairedGridTaylorRow hC (pts i) idx axis center s (P j) p (v i) (time i) l b (degree p hp j)
  have size (i) : d ≤ ‖den i‖ := pairedGridDenominator hC (pts i) idx
  refine ⟨fun i => (den i^b)⁻¹,fun i => ?_,fun i j => ?_⟩
  · rw [norm_inv,norm_pow]; exact inv_anti₀ (pow_pos dp _) (pow_le_pow_left₀ dp.le (size i) _)
  · let z := pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)
    rw [(bound j p hp).2.2 z]
    have eqn : eval z (map (eval p) (pol j)) = (den i)^b*pairedTaylorValue (pts i) idx (map (eval p) (P j)) :=
      (rep i j).2
    rw [eqn,inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.mp (dp.trans_le (size i))))]

/-- Restoring the bounded common denominator in each row costs at most K^ℓ. -/
theorem determinantOfScaledRows {ℓ : ℕ} (M N : Matrix (Fin ℓ) (Fin ℓ) ℂ) (row : Fin ℓ → ℂ)
    (K : ℝ) (bound : ∀ i, ‖row i‖ ≤ K) (entry : ∀ i j, M i j = row i*N i j) :
    ‖M.det‖ ≤ K^ℓ*‖N.det‖ := by
  have mat : M = Matrix.of fun i j => row i*N i j := Matrix.ext entry
  rw [mat,Matrix.det_mul_column row N,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using prod_le_prod₀ (s := (univ : Finset (Fin ℓ))) (fun i _ => norm_nonneg (row i)) (fun i _ => bound i)

/-- Free-variable determinant estimate on the normalized, unmodified
conjugate section matrix of actual balanced incidence points. In the
ambient case r=4 and the time variable gives dimension five. -/
theorem pairedFreeGridDeterminant {r ℓ : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : Fin ℓ → MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R w : Option (Fin r) → ℝ) (pos : ∀ i, 0 ≤ R i)
    (hw : ∀ i, 0 < w i) (l b : ℕ) (degree : ∀ p ∈ S, ∀ j m, m ∈ (map (eval p) (P j)).support →
      (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b) :
    let q := 1/((r+1:ℕ):ℝ)
    let c := 1/(((r+1).factorial:ℝ)*∏ i, w i)
    let W := ∑ i, w i
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ p ∈ S, ∀ (pts : Fin ℓ → PairedDirectionPoint A B θ C₀)
      (v : Fin ℓ → ℂ), (∀ i, eval p s*v i = (pts i).z) →
      (∀ i j, ‖pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i) j‖ ≤ R j*X^(-w j)) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) idx (map (eval p) (P j))).det‖ ≤
        C*X^(-((c⁻¹)^q*(ℓ:ℝ)^(q+1)/(q+1)-(ℓ:ℝ)*(W+2))) := by
  intro q c W
  obtain ⟨H,K,hn,kp,model⟩ := pairedGridTaylorMatrix (A := A) (B := B) (θ := θ) hC idx axis center s P S compact R l b degree
  let C := K^ℓ*((ℓ:ℝ)*H)^ℓ
  have nn : 0 ≤ C := mul_nonneg (pow_nonneg kp.le _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) _)
  refine ⟨1+C,by linarith,?_⟩
  intro X hX p hp pts v time box
  let z := fun i => pairedTaylorVariables (pts i) idx (fun k => eval p (center k)) (v i)
  obtain ⟨G,columns,rows⟩ := model p hp
  obtain ⟨row,rowBound,entry⟩ := rows pts v time
  let N := Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m
  have det := determinantOfScaledRows (Matrix.of fun i j => pairedTaylorValue (pts i) idx (map (eval p) (P j)))
    N row K rowBound entry
  have upper := freeTaylorDeterminant w hw R pos H hn ℓ X hX G columns z box
  have dim : Fintype.card (Option (Fin r)) = r+1 := by simp
  rw [dim] at upper
  apply det.trans ((mul_le_mul_of_nonneg_left upper (pow_nonneg kp.le _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show C ≤ 1+C by linarith) (Real.rpow_nonneg (zero_le_one.trans hX) _)

end
end SquareFreeQuintic
