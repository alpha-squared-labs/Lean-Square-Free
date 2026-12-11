/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.DeterminantMethod
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix NumberField
noncomputable section

/-- A separate rank-k approximant at every singular value gives a
pointwise bound on the determinant, with all entry errors explicit. -/
theorem determinantOfEntryErrors {ℓ : ℕ} (H : Matrix (Fin ℓ) (Fin ℓ) ℂ) (err : Fin ℓ → ℝ)
    (approx : ∀ k : Fin ℓ, ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ, B.rank ≤ k.val ∧
      ∀ i j, ‖H i j-B i j‖ ≤ err k) : ‖H.det‖ ≤ ∏ k, (ℓ : ℝ)*err k := by
  have det : ‖H.det‖ = ∏ k : Fin ℓ, (toEuclideanLin H).singularValues k := by
    rw [← LinearMap.det_toLpLin 2 H,← LinearMap.normDet_eq_norm_det,LinearMap.normDet_eq_prod_singularValues,
      finrank_euclideanSpace,Fintype.card_fin,Fin.prod_univ_eq_prod_range]
  rw [det]
  apply prod_le_prod₀ (s := (univ : Finset (Fin ℓ))) (fun k _ => (toEuclideanLin H).singularValues_nonneg k)
  intro k _
  obtain ⟨B,rk,close⟩ := approx k
  exact singularValueOfEntryApprox H B k rk (err k) close

/-- Compare a common bound at all complex embeddings with the good-prime
power, with the extension degree appearing exactly once in the norm. -/
theorem normCutOfConjugateBounds {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (M : Matrix (Fin ℓ) (Fin ℓ) (RingOfIntegers L)) (Q w : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (upper : U < (Q : ℝ)^w) (bound : ∀ σ : L →+* ℂ, ‖σ (M.det : L)‖ ≤ U) :
    (Algebra.norm ℤ M.det).natAbs < Q^(Module.finrank ℚ L * w) := by
  have hnorm := RingOfIntegers.abs_norm_le_pow M.det bound
  have positive : Module.finrank ℚ L ≠ 0 := (Module.finrank_pos (R := ℚ) (M := L)).ne'
  have strict := hnorm.trans_lt (pow_lt_pow_left₀ upper hU positive)
  rw [← pow_mul,Nat.mul_comm w] at strict
  rw [← Int.cast_abs,← Int.natCast_natAbs] at strict
  exact_mod_cast strict

/-- In each conjugate chart restore both row factors and column weights before
comparing with the integral norm. A common strict upper bound is compared
with the good-prime power before taking the field degree. -/
theorem normCutOfConjugateApproximations {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (M : Matrix (Fin ℓ) (Fin ℓ) (RingOfIntegers L)) (Q w : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (upper : U < (Q : ℝ)^w)
    (charts : ∀ σ : L →+* ℂ, ∃ (H : Matrix (Fin ℓ) (Fin ℓ) ℂ) (row col : Fin ℓ → ℂ) (err : Fin ℓ → ℝ),
      (∀ i j, σ (M i j : L) = row i * (col j * H i j)) ∧
      (∀ k : Fin ℓ, ∃ B : Matrix (Fin ℓ) (Fin ℓ) ℂ, B.rank ≤ k.val ∧ ∀ i j, ‖H i j-B i j‖ ≤ err k) ∧
      (∏ i, ‖row i‖)*(∏ j, ‖col j‖)*(∏ k, (ℓ : ℝ)*err k) ≤ U) :
    (Algebra.norm ℤ M.det).natAbs < Q^(Module.finrank ℚ L * w) := by
  classical
  have bound (σ : L →+* ℂ) : ‖σ (M.det : L)‖ ≤ U := by
    obtain ⟨H,row,col,err,entry,approx,size⟩ := charts σ
    let φ := σ.comp (algebraMap (RingOfIntegers L) L)
    have mat : φ.mapMatrix M = Matrix.of (fun i j => row i*(Matrix.of (fun i j => col j*H i j)) i j) :=
      Matrix.ext entry
    have estimate := determinantOfEntryErrors H err approx
    change ‖φ M.det‖ ≤ U
    rw [RingHom.map_det,mat,Matrix.det_mul_column,Matrix.det_mul_row,norm_mul,norm_mul,norm_prod,norm_prod,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left estimate (mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _))
      (prod_nonneg (fun _ _ => norm_nonneg _)))).trans size
  exact normCutOfConjugateBounds M Q w U hU upper bound

end
end SquareFreeQuintic
