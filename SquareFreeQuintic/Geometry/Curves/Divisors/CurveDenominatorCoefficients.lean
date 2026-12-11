/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveParameterDenominator

/-! Coefficient height of the binary denominator in the original integral chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem productCoeff (U V : Polynomial ℤ) (n : ℕ) (A B : ℝ) (a : 0≤A)
    (b : 0≤B) (hu : ∀ i≤n, |(U.coeff i:ℝ)|≤A) (hv : ∀ i≤n, |(V.coeff i:ℝ)|≤B)
    (i : ℕ) (hi : i≤n) : |((U*V).coeff i:ℝ)|≤((n:ℝ)+1)*(A*B) := by
  rw [coeff_mul,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ antidiagonal i, A*B := by
      apply sum_le_sum
      intro w mem
      have eqn := mem_antidiagonal.mp mem
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (hu _ (by omega)) (hv _ (by omega)) (abs_nonneg _) a
    _ = ((i:ℝ)+1)*(A*B) := by simp
    _ ≤ _ := by gcongr

/-- The constant depends on the fixed chart and functional. Only the
dehomogenized coefficients of the sampled integral lifts enter the estimate. -/
theorem curveDenominatorCoeffBound {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (ℓ : 𝓞 L →ₗ[ℤ] ℤ) :
    ∃ W : ℝ, 0≤W ∧ ∀ (U V : Fin 5 → MvPolynomial (Fin 2) ℤ) (n : ℕ) (B : ℝ), 0≤B →
      (∀ i j, |((MvPolynomial.aeval ![Polynomial.X,1] (U i):Polynomial ℤ).coeff j:ℝ)|≤B ∧
        |((MvPolynomial.aeval ![Polynomial.X,1] (V i):Polynomial ℤ).coeff j:ℝ)|≤B) →
      (curveParameterDenominator T ℓ U V).IsHomogeneous n →
      ∀ z, |((MvPolynomial.aeval ![Polynomial.X,1] (curveParameterDenominator T ℓ U V):Polynomial ℤ).coeff z:ℝ)|
        ≤ W*((n:ℝ)+1)^2*B^3 := by
  let c (i j k : Fin 5) := ℓ (T.B i*T.B j*T.B k)
  let W := ∑ i,∑ j,∑ k, |(c i j k:ℝ)|
  have wp : 0≤W := by dsimp [W]; positivity
  refine ⟨W,wp,?_⟩
  intro U V n B bp coeff hom z
  let ev := MvPolynomial.aeval (R := ℤ) (![Polynomial.X,1] : Fin 2 → Polynomial ℤ)
  let p := ev (curveParameterDenominator T ℓ U V)
  by_cases hn : z≤n
  · let J := ((n:ℝ)+1)^2*B^3
    have triple (i j k) : |(((ev (U i)*ev (U j))*ev (V k)).coeff z:ℝ)|≤J := by
      have h := productCoeff (ev (U i)*ev (U j)) (ev (V k)) n (((n:ℝ)+1)*(B*B)) B
        (by positivity) bp (productCoeff _ _ n B B bp bp (fun l _ => (coeff i l).1) (fun l _ => (coeff j l).1)) (fun l _ => (coeff k l).2) z hn
      exact h.trans_eq (by dsimp [J]; ring)
    change |(p.coeff z:ℝ)|≤_
    have id : p=∑ i,∑ j,∑ k,Polynomial.C (c i j k)*((ev (U i)*ev (U j))*ev (V k)) := by
      simp [p,curveParameterDenominator,c,ev]
    rw [id]
    simp only [finsetSum_coeff,coeff_C_mul,Int.cast_sum,Int.cast_mul]
    have linear {ι : Type} [Fintype ι] (v w : ι → ℝ) (le : ∀ i,|v i|≤w i*J) : |∑ i,v i|≤(∑ i,w i)*J :=
      (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => le i)).trans_eq (sum_mul ..).symm)
    change _ ≤ W*((n:ℝ)+1)^2*B^3
    rw [mul_assoc]
    exact linear _ _ (fun i => linear _ _ (fun j => linear _ _ (fun k => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (triple i j k) (abs_nonneg _))))
  · have ht := hom.natDegree_aeval_X_one_le
    have zero := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht (lt_of_not_ge hn))
    rw [zero,Int.cast_zero,abs_zero]
    positivity

end
end SquareFreeQuintic
