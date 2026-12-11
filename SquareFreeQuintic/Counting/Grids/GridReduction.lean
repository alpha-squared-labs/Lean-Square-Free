/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.GridCoordinates
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix Module
noncomputable section

private abbrev IntMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

private def rowNorm {n : ℕ} (v : Fin n → ℤ) : ℝ := ‖fun j => (v j : ℝ)‖

private theorem entry_le {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    |(v j : ℝ)| ≤ rowNorm v := norm_le_pi_norm (fun k => (v k : ℝ)) j

private theorem rowNorm_perm {n : ℕ} (v : Fin n → ℤ) (e : Equiv.Perm (Fin n)) :
    rowNorm (v ∘ e) = rowNorm v := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => entry_le v (e j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa [rowNorm] using entry_le (v ∘ e) (e.symm j)

private def rowHeight {n : ℕ} (v : Fin n → ℤ) := univ.sup fun j => (v j).natAbs

private theorem rowHeight_cast {n : ℕ} (v : Fin n → ℤ) : (rowHeight v : ℝ) = rowNorm v := by
  apply le_antisymm
  · by_cases h : Nonempty (Fin n)
    · have ⟨j,_,hj⟩ := univ.exists_mem_eq_sup (f := fun j => (v j).natAbs) univ_nonempty
      unfold rowHeight
      rw [hj]
      simpa using entry_le v j
    · have := not_nonempty_iff.mp h
      simp [rowHeight, rowNorm]
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (rowHeight v : ℝ))).mpr
    intro j
    simpa [rowHeight] using (Nat.cast_le (α := ℝ)).mpr (le_sup (f := fun j => (v j).natAbs) (mem_univ j))

private theorem norm_attained {n : ℕ} (v : Fin (n+1) → ℤ) :
    ∃ j, rowNorm v = |(v j : ℝ)| := by
  obtain ⟨j,_,hj⟩ := univ.exists_mem_eq_sup (f := fun j => (v j).natAbs) univ_nonempty
  exact ⟨j, by rw [← rowHeight_cast]; simpa [rowHeight] using congrArg (Nat.cast : ℕ → ℝ) hj⟩

private def lower {n : ℕ} (a : ℤ) (c : Fin n → ℤ) (S : IntMatrix n) : IntMatrix (n+1) :=
  Matrix.of (Fin.cons (Fin.cons a 0) (fun i => Fin.cons (c i) (S i)))

private theorem det_lower {n : ℕ} (a : ℤ) (c : Fin n → ℤ) (S : IntMatrix n) :
    (lower a c S).det = a*S.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [lower, Fin.cons, submatrix]
  exact Or.inl rfl

private theorem lower_mul_head {n : ℕ} (a : ℤ) (c : Fin n → ℤ) (S : IntMatrix n)
    (B : IntMatrix (n+1)) (k : Fin (n+1)) :
    (lower a c S * B) 0 k = a*B 0 k := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, lower]

private theorem lower_mul_tail {n : ℕ} (a : ℤ) (c : Fin n → ℤ) (S : IntMatrix n)
    (B : IntMatrix (n+1)) (i : Fin n) (k : Fin (n+1)) :
    (lower a c S * B) i.succ k = c i*B 0 k + ∑ l, S i l*B l.succ k := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, lower]

private def projected {n : ℕ} (B : IntMatrix (n+1)) : IntMatrix n :=
  Matrix.of fun i k => B 0 0 * B i.succ k.succ - B i.succ 0 * B 0 k.succ

private theorem det_projected {n : ℕ} (B : IntMatrix (n+1)) :
    B 0 0 * (projected B).det = (B 0 0)^n * B.det := by
  let a := B 0 0
  let L := lower 1 (fun i => -B i.succ 0) (diagonal (fun _ => a))
  have tail (i : Fin n) (k : Fin (n+1)) :
      (L*B) i.succ k = a*B i.succ k - B i.succ 0*B 0 k := by
    rw [lower_mul_tail]
    simp [diagonal_apply, ite_mul]
    ring
  have corner : (L*B).submatrix Fin.succ Fin.succ = projected B := by
    ext i k
    exact tail i k.succ
  have zero (i : Fin n) : (L*B) i.succ 0 = 0 := by rw [tail]; dsimp [a]; ring
  have expand : (L*B).det = a*(projected B).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, zero, mul_zero, zero_mul,
      sum_const_zero, add_zero, corner]
    rw [lower_mul_head, one_mul]
  rw [← expand, det_mul, det_lower, det_diagonal]
  simp [a]

private theorem nearest_shift (x a : ℤ) (ha : a ≠ 0) :
    ∃ k : ℤ, 2 * |((k*a+x : ℤ) : ℝ)| ≤ |(a : ℝ)| := by
  let m := a.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr ha
  have lo := Int.le_bmod (x := x) hm
  have hi := Int.bmod_lt (x := x) hm
  have rem : 2 * |x.bmod m| ≤ (m : ℤ) := by
    rw [abs_eq_max_neg]; omega
  have div := Int.bdiv_add_bmod x m
  have eqn : (a.sign * a) = (m : ℤ) := by simp [m]
  refine ⟨-x.bdiv m * a.sign,?_⟩
  have h : -x.bdiv m * a.sign * a + x = x.bmod m := by
    rw [mul_assoc, eqn]
    linarith
  rw [h]
  exact_mod_cast (show 2 * |x.bmod m| ≤ |a| by simpa [m] using rem)

/-- Lift one row of the projected lattice, choosing the nearest first coordinate. -/
private theorem lift_norm {n : ℕ} (v w : Fin (n+1) → ℤ) (p : Fin n → ℤ)
    (pivot : rowNorm v = |(v 0 : ℝ)|) (pos : 0 < rowNorm v)
    (minimal : rowNorm v ≤ rowNorm w) (small : 2*|(w 0 : ℝ)| ≤ |(v 0 : ℝ)|)
    (rel : ∀ k, v 0*w k.succ - w 0*v k.succ = p k) :
    rowNorm v * rowNorm w ≤ 2*rowNorm p := by
  obtain ⟨j,maximal⟩ := norm_attained w
  refine Fin.cases (motive := fun j => rowNorm w = |(w j : ℝ)| → _) (fun h => ?_)
    (fun k h => ?_) j maximal
  · linarith
  · have eqn : (v 0 : ℝ)*(w k.succ : ℝ) = (p k : ℝ) + (w 0 : ℝ)*(v k.succ : ℝ) := by
      have t : (v 0 : ℝ)*(w k.succ : ℝ) - (w 0 : ℝ)*(v k.succ : ℝ) = (p k : ℝ) := by exact_mod_cast rel k
      linarith
    have bound : rowNorm v * rowNorm w ≤ rowNorm p + |(w 0 : ℝ)| * rowNorm v := calc
      _ = |(v 0 : ℝ)*(w k.succ : ℝ)| := by rw [pivot,h,abs_mul]
      _ ≤ |(p k : ℝ)| + |(w 0 : ℝ)| * |(v k.succ : ℝ)| := by rw [eqn,← abs_mul]; exact abs_add_le .. 
      _ ≤ _ := add_le_add (entry_le p k) (mul_le_mul_of_nonneg_left (entry_le v _) (abs_nonneg _))
    rw [← pivot] at small
    nlinarith [mul_le_mul_of_nonneg_right (small.trans minimal) pos.le]

private theorem product_cancel (n : ℕ) (d x y C z t : ℝ) (hd : 0 < d)
    (step : d^n*x ≤ 2^n*y) (bound : y ≤ C*z) (det : d*z = d^n*t) :
    d*x ≤ 2^n*C*t := by
  apply le_of_mul_le_mul_left (a := d^n) _ (pow_pos hd n)
  calc
    d^n*(d*x) = d*(d^n*x) := by ring
    _ ≤ d*(2^n*(C*z)) :=
      mul_le_mul_of_nonneg_left (step.trans (mul_le_mul_of_nonneg_left bound (by positivity))) hd.le
    _ = (2^n*C)*(d*z) := by ring
    _ = _ := by rw [det]; ring

private theorem pivot_step {n : ℕ} (B : IntMatrix (n+1)) (S : IntMatrix n)
    (unit : IsUnit S.det) (C : ℝ) (ih : (∏ i, rowNorm ((S*projected B) i)) ≤ C*|((projected B).det : ℝ)|)
    (pivot : rowNorm (B 0) = |(B 0 0 : ℝ)|) (pos : 0 < rowNorm (B 0))
    (minimal : ∀ (W : IntMatrix (n+1)), IsUnit W.det → ∀ i, rowNorm (B 0) ≤ rowNorm ((W*B) i)) :
    ∃ W : IntMatrix (n+1), IsUnit W.det ∧ (∏ i, rowNorm ((W*B) i)) ≤ (2^n*C)*|(B.det : ℝ)| := by
  let a := B 0 0
  let d := rowNorm (B 0)
  have ha : a ≠ 0 := by intro h; rw [pivot,show B 0 0 = 0 from h] at pos; simp at pos
  let t (i : Fin n) (k : Fin (n+1)) := ∑ l, S i l * B l.succ k
  choose s hs using fun i => nearest_shift (t i 0) a ha
  let W := lower 1 s S
  let E := W*B
  have hW : IsUnit W.det := by simpa [W,det_lower] using unit
  have head : E 0 = B 0 := by ext k; simp [E,W,lower_mul_head]
  have tail (i : Fin n) (k : Fin (n+1)) : E i.succ k = s i*B 0 k + t i k := lower_mul_tail .. 
  have bounds (i : Fin n) : d*rowNorm (E i.succ) ≤ 2*rowNorm ((S*projected B) i) := by
    apply lift_norm (B 0) (E i.succ) _ pivot pos (minimal W hW _)
    · rw [tail]; exact hs i
    intro k
    calc
      _ = B 0 0*t i k.succ - t i 0*B 0 k.succ := by rw [tail,tail]; ring
      _ = _ := by
        simp only [Matrix.mul_apply, projected, Matrix.of_apply, t, mul_sum, sum_mul, ← sum_sub_distrib]
        apply sum_congr rfl
        intro l _
        ring
  have product := prod_le_prod₀ (s := univ) (fun (i : Fin n) _ => mul_nonneg (show 0 ≤ d from pos.le) (show 0 ≤ rowNorm (E i.succ) from norm_nonneg _)) (fun i _ => bounds i)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at product
  have determinant : d * |((projected B).det : ℝ)| = d^n * |(B.det : ℝ)| := by
    rw [show d = |(B 0 0 : ℝ)| from pivot, ← abs_pow, ← abs_mul, ← abs_mul]
    congr 1
    exact_mod_cast det_projected B
  refine ⟨W,hW,?_⟩
  rw [Fin.prod_univ_succ,show (W*B) 0 = B 0 from head]
  change d * (∏ i : Fin n, rowNorm (E i.succ)) ≤ (2^n*C) * |(B.det : ℝ)|
  exact product_cancel n d _ _ C _ _ pos product ih determinant

private def reductionConstant : ℕ → ℝ
  | 0 => 1
  | n+1 => 2^n * reductionConstant n

private theorem constant_pos (n : ℕ) : 0 < reductionConstant n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos (by positivity) ih

private theorem minimal_first {n : ℕ} (A : IntMatrix (n+1)) :
    ∃ U : IntMatrix (n+1), IsUnit U.det ∧ ∀ V : IntMatrix (n+1), IsUnit V.det → ∀ i,
      rowNorm ((U*A) 0) ≤ rowNorm ((V*A) i) := by
  classical
  let G := {W : IntMatrix (n+1) // IsUnit W.det}
  have : Nonempty G := ⟨⟨1,by simp⟩⟩
  let f (g : G) := rowHeight ((g.val*A) 0)
  let u := Function.argmin f
  refine ⟨u.val,u.property,?_⟩
  intro V hV i
  let e := Equiv.swap 0 i
  let V' := V.submatrix e id
  have unit : IsUnit V'.det := by
    rw [Matrix.det_permute]
    exact (Equiv.Perm.sign e).isUnit.mul hV
  have r : (V'*A) 0 = (V*A) i := by
    change (V*A) (e 0) = _
    simp [e]
  rw [← rowHeight_cast, ← rowHeight_cast, ← r]
  exact_mod_cast (not_lt.mp (Function.not_lt_argmin f (⟨V',unit⟩ : G)))

private theorem matrix_reduction (n : ℕ) (A : IntMatrix n) :
    ∃ U : IntMatrix n, IsUnit U.det ∧ (∏ i, rowNorm ((U*A) i)) ≤ reductionConstant n * |(A.det : ℝ)| := by
  induction n with
  | zero => exact ⟨1,by simp,by simp [reductionConstant]⟩
  | succ n ih =>
    obtain ⟨U,hU,least⟩ := minimal_first A
    by_cases hzero : rowNorm ((U*A) 0) = 0
    · refine ⟨U,hU,?_⟩
      rw [Fin.prod_univ_succ,hzero,zero_mul]
      exact mul_nonneg (constant_pos _).le (abs_nonneg _)
    obtain ⟨j,hj⟩ := norm_attained ((U*A) 0)
    let e := Equiv.swap 0 j
    let B := (U*A).submatrix id e
    have norm (W : IntMatrix (n+1)) (i : Fin (n+1)) : rowNorm ((W*B) i) = rowNorm (((W*U)*A) i) := by
      rw [Matrix.mul_assoc W U A]
      change rowNorm (((W*(U*A)) i) ∘ e) = _
      exact rowNorm_perm _ _
    have first : rowNorm (B 0) = rowNorm ((U*A) 0) := rowNorm_perm ((U*A) 0) e
    have pivot : rowNorm (B 0) = |(B 0 0 : ℝ)| := by
      change rowNorm (B 0) = |((U*A) 0 (e 0) : ℝ)|
      rw [first, show e 0 = j by simp [e]]
      exact hj
    have pos : 0 < rowNorm (B 0) := first.symm ▸ (lt_of_le_of_ne (show 0 ≤ rowNorm ((U*A) 0) from norm_nonneg _) (Ne.symm hzero))
    obtain ⟨S,hS,est⟩ := ih (projected B)
    obtain ⟨W,hW,step⟩ := pivot_step B S hS _ est pivot pos (fun W hw i => by
      rw [first,norm]
      exact least _ (by rw [det_mul]; exact hw.mul hU) i)
    refine ⟨W*U,by rw [det_mul]; exact hW.mul hU,?_⟩
    have hu : |(U.det : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp hU
    have hd : |B.det| = |(U*A).det| := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e _
    have eqn : |(B.det : ℝ)| = |(A.det : ℝ)| := calc
      _ = |((U*A).det : ℝ)| := by exact_mod_cast hd
      _ = _ := by rw [det_mul,Int.cast_mul,abs_mul,hu,one_mul]
    simpa only [norm,eqn,reductionConstant] using step

/-- The five-dimensional grid case of the full-lattice basis bound used by
OpenAI Math. The product of the sup norms of the rows is at most `1024`
times the covolume, uniformly in the mesh and signed cell origin.
The unimodular basis works for every point in the cell. -/
theorem existsReducedGridBasis (M : ℕ) (c : Fin 4 → ℤ) :
    ∃ b : Basis (Fin 5) ℤ (Fin 5 → ℤ),
      (∏ i, ‖gridBasisMatrix M c b i‖) ≤ 1024 * |(gridBasisMatrix M c b).det| := by
  let A := (lower 1 (-c) (diagonal (fun _ => (M : ℤ)))).transpose
  obtain ⟨U,hU,product⟩ := matrix_reduction 5 A
  let e := Pi.basisFun ℤ (Fin 5)
  let b := e.map (U.transpose.toLinearEquiv e (by simpa using hU))
  have basisRow (i : Fin 5) : b i = U i := by
    change Matrix.toLin e e U.transpose (e i) = U i
    rw [Matrix.toLin_self]
    ext j
    simp [e, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply, mul_ite]
  have grid (i : Fin 5) (k : Fin 5) : (U*A) i k = gridLatticeVector M c (b i) k := by
    rw [basisRow]
    cases k using Fin.cases with
    | zero =>
      rw [Matrix.mul_apply,Fin.sum_univ_succ]
      simp [A,Function.swap,lower,gridLatticeVector]
    | succ j =>
      rw [Matrix.mul_apply,Fin.sum_univ_succ]
      simp [A,Function.swap,lower,gridLatticeVector,diagonal_apply,mul_ite]
      ring
  have eqn : gridBasisMatrix M c b = (U*A).map (Int.castRingHom ℝ) := by
    ext i k
    exact congrArg (Int.cast : ℤ → ℝ) (grid i k).symm
  refine ⟨b,?_⟩
  rw [eqn, show ((U*A).map (Int.castRingHom ℝ)).det = ((U*A).det : ℝ) from
    ((Int.castRingHom ℝ).map_det (U*A)).symm, det_mul]
  have hu : |(U.det : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp hU
  change (∏ i, rowNorm ((U*A) i)) ≤ 1024 * |((U.det*A.det : ℤ) : ℝ)|
  rw [Int.cast_mul, abs_mul, hu, one_mul]
  norm_num [reductionConstant] at product
  exact product

end
end SquareFreeQuintic
