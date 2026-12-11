/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.PairedGrid
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section
namespace SquareFreeQuintic
open Module Finset
noncomputable section

/-- The integer matrix of the unscaled grid map, expressed on a freely
chosen integral basis. Rows are the actual real grid vectors. -/
def gridBasisMatrix (M : ℕ) (c : Fin 4 → ℤ) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i k => (gridLatticeVector M c (b i) k : ℝ)

private def gridRealMap (M : ℕ) (c : Fin 4 → ℤ) : (Fin 5 → ℤ) →ₗ[ℤ] (Fin 5 → ℝ) where
  toFun q i := (gridLatticeVector M c q i : ℝ)
  map_add' x y := by ext i; cases i using Fin.cases <;> simp [gridLatticeVector]; ring
  map_smul' n x := by ext i; cases i using Fin.cases <;> simp [gridLatticeVector]; ring

private theorem gridBasisExpansion (M : ℕ) (c : Fin 4 → ℤ) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ))
    (q : Fin 5 → ℤ) :
    (∑ j, (b.repr q j : ℝ) • gridBasisMatrix M c b j) =
      fun k => (gridLatticeVector M c q k : ℝ) := by
  change (∑ j, (b.repr q j : ℝ) • gridRealMap M c (b j)) = gridRealMap M c q
  simpa only [map_sum, map_smul, Int.cast_smul_eq_zsmul] using congrArg (gridRealMap M c) (b.sum_repr q)

/-- Replacing a row by the lattice vector bounds a coordinate of q in any
integral basis with bounded product of row sup norms relative to its
determinant. The determinant expansion contributes the factor `5!`. -/
theorem gridCramerCoordinates (M : ℕ) (c : Fin 4 → ℤ) (b : Basis (Fin 5) ℤ (Fin 5 → ℤ))
    (C : ℝ) (det : (gridBasisMatrix M c b).det ≠ 0)
    (prod : (∏ i, ‖gridBasisMatrix M c b i‖) ≤ C * |(gridBasisMatrix M c b).det|) :
    ∀ (q : Fin 5 → ℤ) (i : Fin 5),
      |(b.repr q i : ℝ)| * ‖gridBasisMatrix M c b i‖ ≤
        120 * C * ‖fun k => (gridLatticeVector M c q k : ℝ)‖ := by
  classical
  let A := gridBasisMatrix M c b
  intro q i
  let v : Fin 5 → ℝ := fun k => (gridLatticeVector M c q k : ℝ)
  have cramer := Matrix.det_updateRow_sum A i (fun j => (b.repr q j : ℝ))
  rw [show (∑ j, (b.repr q j : ℝ) • A j) = v from gridBasisExpansion M c b q, smul_eq_mul] at cramer
  let B := A.updateRow i v
  have had := Matrix.abv_det_le_factorial_prod B AbsoluteValue.abs
    (b := fun j => ‖B j‖) (fun j k => by simpa using norm_le_pi_norm (B j) k)
  have rowProd : (∏ j, ‖B j‖) * ‖A i‖ = ‖v‖ * ∏ j, ‖A j‖ := by
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => ‖A j‖) (mem_univ i)]
    have erase : (∏ j ∈ univ.erase i, ‖B j‖) = ∏ j ∈ univ.erase i, ‖A j‖ := by
      apply prod_congr rfl
      intro j hj
      rw [show B j = A j from Matrix.updateRow_ne (ne_of_mem_erase hj)]
    rw [erase,show B i = v from Matrix.updateRow_self]; ring
  have h : (|(b.repr q i : ℝ)| * ‖A i‖) * |A.det| ≤ (120 * C * ‖v‖) * |A.det| := calc
    _ = |B.det| * ‖A i‖ := by rw [show B.det = _ from cramer, abs_mul]; ring
    _ ≤ (120 * ∏ j, ‖B j‖) * ‖A i‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [Nat.factorial] using had
    _ = 120 * (‖v‖ * ∏ j, ‖A j‖) := by rw [mul_assoc,rowProd]
    _ ≤ 120 * (‖v‖ * (C * |A.det|)) := by gcongr
    _ = _ := by ring
  exact le_of_mul_le_mul_right h (abs_pos.mpr det)

private theorem gridNonzero {M : ℕ} (hM : 0 < M) (c : Fin 4 → ℤ) {q : Fin 5 → ℤ} (hq : q ≠ 0) :
    gridLatticeVector M c q ≠ 0 := by
  intro h
  have z : q 0 = 0 := congrFun h 0
  apply hq
  funext k
  refine Fin.cases z (fun i => ?_) k
  have v := congrFun h i.succ
  simpa [gridLatticeVector,z, Nat.ne_of_gt hM] using v

/-- The Euclidean minimum from the layer parameter is at most three times
the real sup norm of every nonzero integral grid vector. -/
theorem gridMinimumLeNorm {M : ℕ} (c : Fin 4 → ℤ) (q : Fin 5 → ℤ)
    (nonzero : gridLatticeVector M c q ≠ 0) :
    gridShortestLength M c ≤ 3 * ‖fun k => (gridLatticeVector M c q k : ℝ)‖ := by
  let v : Fin 5 → ℝ := fun k => (gridLatticeVector M c q k : ℝ)
  have lower := Nat.sInf_le (show gridVectorNormSq (gridLatticeVector M c q) ∈ gridSquaredLengths M c
    from ⟨q,nonzero,rfl⟩)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (Nat.cast_le.mpr lower).trans ?_⟩
  change ((∑ i, (gridLatticeVector M c q i).natAbs^2 : ℕ) : ℝ) ≤ (3 * ‖v‖)^2
  push_cast
  calc
    _ ≤ ∑ _i : Fin 5, ‖v‖^2 := sum_le_sum (fun i _ => by
      have e : ((gridLatticeVector M c q i).natAbs : ℝ) = ‖v i‖ := by simp [v]
      rw [e]
      gcongr
      exact norm_le_pi_norm v i)
    _ ≤ _ := by simp; nlinarith [sq_nonneg ‖v‖]

/-- At the cell containing the direction of q, all five transformed
coordinates have size at most the pivot. Includes positive and negative pivots. -/
theorem occupiedGridVectorNorm (M : ℕ) (q : Fin 5 → ℤ) (pivot : q 0 ≠ 0) :
    let c := directionGridCell M (fun i => (q i.succ : ℝ)/(q 0 : ℝ))
    ‖fun k => (gridLatticeVector M c q k : ℝ)‖ ≤ |(q 0 : ℝ)| := by
  intro c
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro k
  refine Fin.cases (by simp [gridLatticeVector]) (fun i => ?_) k
  let x := (M : ℝ)*((q i.succ : ℝ)/(q 0 : ℝ))
  have fl : (c i : ℝ) ≤ x := Int.floor_le x
  have fr : x < (c i : ℝ)+1 := Int.lt_floor_add_one x
  have p : (q 0 : ℝ) ≠ 0 := by exact_mod_cast pivot
  have eqn : (gridLatticeVector M c q i.succ : ℝ) = (x-(c i : ℝ))*(q 0 : ℝ) := by
    simp [gridLatticeVector,x]
    field_simp
  rw [eqn,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr fl)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- A determinant-controlled integral basis, the half-open cell, its upper
layer edge and the pivot height yield the short-coordinate bounds. One
constant works for both blocks whenever the basis-product bounds agree. -/
theorem gridLayerCoordinateHeight {M : ℕ} (hM : 0 < M) (c : Fin 4 → ℤ)
    (b : Basis (Fin 5) ℤ (Fin 5 → ℤ)) {C H X a m j τ : ℝ}
    (hC : 0 ≤ C) (hX : 0 < X)
    (prod : (∏ i, ‖gridBasisMatrix M c b i‖) ≤ C*|(gridBasisMatrix M c b).det|)
    (layer : X^(m/5) / gridShortestLength M c ≤ X^(j+τ))
    (q : Fin 5 → ℤ) (pivot : q 0 ≠ 0)
    (cell : c = directionGridCell M (fun i => (q i.succ : ℝ)/(q 0 : ℝ)))
    (ht : |(q 0 : ℝ)| ≤ H*X^(a/5)) (i : Fin 5) :
    |(b.repr q i : ℝ)| ≤ 360*C*H*X^((a-m)/5+j+τ) := by
  let A := gridBasisMatrix M c b
  have nz (k : Fin 5) : ‖A k‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro e
    apply gridNonzero hM c (b.ne_zero k)
    funext t
    have eqn : (gridLatticeVector M c (b k) t : ℝ) = 0 := congrFun e t
    exact_mod_cast eqn
  have det : A.det ≠ 0 := by
    intro zero
    have pos : 0 < ∏ k, ‖A k‖ := prod_pos (fun k _ => lt_of_le_of_ne (norm_nonneg _) (nz k).symm)
    have bound : (∏ k, ‖A k‖) ≤ 0 := by simpa [zero] using (show (∏ k, ‖A k‖) ≤ C*|A.det| from prod)
    exact pos.not_ge bound
  have cramer := gridCramerCoordinates M c b C det prod q i
  have minimum := gridMinimumLeNorm c (b i) (gridNonzero hM c (b.ne_zero i))
  have norm : ‖fun k => (gridLatticeVector M c q k : ℝ)‖ ≤ H*X^(a/5) := by
    exact (cell ▸ occupiedGridVectorNorm M q pivot).trans ht
  have lenPos := gridShortestLength_pos M c
  have coeff : |(b.repr q i : ℝ)| * gridShortestLength M c ≤ 360*C*(H*X^(a/5)) := calc
    _ ≤ |(b.repr q i : ℝ)| * (3*‖A i‖) := mul_le_mul_of_nonneg_left minimum (abs_nonneg _)
    _ = 3*(|(b.repr q i : ℝ)| * ‖A i‖) := by ring
    _ ≤ 3*(120*C*(H*X^(a/5))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact cramer.trans (mul_le_mul_of_nonneg_left norm (by positivity))
    _ = _ := by ring
  have upper := (div_le_iff₀ lenPos).mp layer
  have hmul : |(b.repr q i : ℝ)| * X^(m/5) ≤ (360*C*(H*X^(a/5)))*X^(j+τ) := calc
    _ ≤ |(b.repr q i : ℝ)| * (X^(j+τ)*gridShortestLength M c) :=
      mul_le_mul_of_nonneg_left upper (abs_nonneg _)
    _ = (|(b.repr q i : ℝ)| * gridShortestLength M c)*X^(j+τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coeff (by positivity)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hX (m/5))
  calc
    _ ≤ _ := hmul
    _ = 360*C*H*X^((a-m)/5+j+τ) * X^(m/5) := by
      rw [mul_assoc (360*C*H), ← Real.rpow_add hX, show (a-m)/5+j+τ+m/5 = a/5+(j+τ) by ring,
        Real.rpow_add hX (a/5) (j+τ)]
      ring

end
end SquareFreeQuintic
