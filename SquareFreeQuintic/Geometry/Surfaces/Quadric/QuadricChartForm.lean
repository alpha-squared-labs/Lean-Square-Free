/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricRadical
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreRuling
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Normal forms for the two integral quadric surfaces and their polynomial charts. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

/-- With `j=1` this is the Segre surface, and with `j=0` it is the quadric cone. -/
def quadricChartForm (j : Fin 2) : QuadraticForm ℂ W :=
  QuadraticMap.proj 0 3 - QuadraticMap.proj 1 (Fin.castSucc j).succ

theorem quadricChartForm_apply (j : Fin 2) (w : W) :
    quadricChartForm j w = w 0*w 3-w 1*w (Fin.castSucc j).succ := rfl

private theorem diagonalPolar (a x y : W) :
    (QuadraticMap.weightedSumSquares ℂ a).polarBilin x y = ∑ i, 2*a i*x i*y i := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply,
    Pi.add_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem diagonalPolarBasis (a x : W) (j : Fin 4) :
    (QuadraticMap.weightedSumSquares ℂ a).polarBilin x (Pi.single j 1) = 2*a j*x j := by
  classical
  rw [diagonalPolar, sum_eq_single j]
  · simp
  · intro i _ off
    simp [off]
  · simp

private def permuteCoordinates (π : Equiv.Perm (Fin 4)) : W ≃ₗ[ℂ] W where
  toFun w := w ∘ π
  invFun w := w ∘ π.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coneCoordinates : W ≃ₗ[ℂ] W where
  toFun w := ![w 0+Complex.I*w 3, Complex.I*w 1, w 2, w 0-Complex.I*w 3]
  invFun w := ![(w 0+w 3)/2, -Complex.I*w 1, w 2, -Complex.I*(w 0-w 3)/2]
  left_inv w := by
    funext i
    fin_cases i
    · change (w 0+Complex.I*w 3+(w 0-Complex.I*w 3))/2 = w 0
      ring
    · change -Complex.I*(Complex.I*w 1) = w 1
      linear_combination -(w 1)*Complex.I_sq
    · rfl
    · change -Complex.I*(w 0+Complex.I*w 3-(w 0-Complex.I*w 3))/2 = w 3
      linear_combination -(w 3)*Complex.I_sq
  right_inv w := by
    funext i
    fin_cases i
    · change (w 0+w 3)/2+Complex.I*(-Complex.I*(w 0-w 3)/2) = w 0
      linear_combination -(w 0-w 3)/2*Complex.I_sq
    · change Complex.I*(-Complex.I*w 1) = w 1
      linear_combination -(w 1)*Complex.I_sq
    · rfl
    · change (w 0+w 3)/2-Complex.I*(-Complex.I*(w 0-w 3)/2) = w 3
      linear_combination (w 0-w 3)/2*Complex.I_sq
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

private theorem coneCoordinatesValue (w : W) :
    quadricChartForm 0 (coneCoordinates w) =
      QuadraticMap.weightedSumSquares ℂ (fun i : Fin 4 => if i = 2 then (0 : ℂ) else 1) w := by
  simp [quadricChartForm_apply, coneCoordinates, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
    smul_eq_mul]
  linear_combination -(w 1^2+w 3^2)*Complex.I_sq

set_option maxHeartbeats 1200000 in
/-- An integral quadric surface over the complex numbers admits one of the two
normal forms specifying a polynomial affine chart. -/
theorem quadricIntegralChartForm (F : P) (irr : Irreducible F)
    (Q : QuadraticForm ℂ W) (form : ∀ x, Q x = aeval x F) :
    ∃ (j : Fin 2) (E : W ≃ₗ[ℂ] W), ∀ x, quadricChartForm j (E x) = Q x := by
  classical
  by_cases nd : Q.polarBilin.Nondegenerate
  · obtain ⟨f⟩ := quadricSegreIsometry Q nd
    exact ⟨1, f.toLinearEquiv, f.map_app⟩
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let r : Fin (finrank ℂ W) ≃ Fin 4 := finCongr (by simp)
  obtain ⟨a₀, ⟨f₀⟩⟩ := Q.equivalent_weightedSumSquares
  let a : W := a₀ ∘ r.symm
  let t : (Fin (finrank ℂ W) → ℂ) ≃ₗ[ℂ] W :=
    { toFun := fun x => x ∘ r.symm
      invFun := fun x => x ∘ r
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := f₀.toLinearEquiv.trans t
  let S := QuadraticMap.weightedSumSquares ℂ a
  have same (x : W) : S (f x) = Q x := by
    rw [← f₀.map_app x, show S = QuadraticMap.weightedSumSquares ℂ a from rfl,
      QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply]
    simp only [smul_eq_mul, ← pow_two]
    change (∑ i : Fin 4, a₀ (r.symm i)*(f₀ x (r.symm i))^2) =
      ∑ i, a₀ i*(f₀ x i)^2
    exact Equiv.sum_comp r.symm (fun i => a₀ i*(f₀ x i)^2)
  have polar (x y : W) : S.polarBilin (f x) (f y) = Q.polarBilin x y := by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← f.map_add, same]
  have hasZero : ∃ k : Fin 4, a k = 0 := by
    by_contra! all
    have symm : Q.polarBilin.IsSymm := ⟨fun x y => QuadraticMap.polar_comm _ x y⟩
    apply nd
    apply symm.isRefl.nondegenerate_iff_separatingLeft.mpr
    intro x dead
    apply f.injective
    rw [map_zero]
    funext i
    have van := dead (f.symm (Pi.single i 1))
    rw [← polar, f.apply_symm_apply] at van
    change S.polarBilin (f x) (Pi.single i 1) = 0 at van
    rw [show S.polarBilin (f x) (Pi.single i 1) = 2*a i*f x i from diagonalPolarBasis _ _ _] at van
    exact (mul_eq_zero.mp van).resolve_left (mul_ne_zero (by norm_num) (all i))
  obtain ⟨k, kz⟩ := hasZero
  have radical (l : Fin 4) (lz : a l = 0) (w : W) : Q.polarBilin w (f.symm (Pi.single l 1)) = 0 := by
    rw [← polar, f.apply_symm_apply]
    rw [show S.polarBilin (f w) (Pi.single l 1) = 2*a l*f w l from diagonalPolarBasis _ _ _, lz]
    ring
  have nonzero : f.symm (Pi.single k 1) ≠ 0 := by
    intro h
    have bad : (Pi.single k 1 : W) = 0 := f.symm.injective (by simpa only [map_zero] using h)
    exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun bad k)
  have uniquely (l : Fin 4) : a l = 0 ↔ l = k := by
    refine ⟨fun lz => ?_, fun h => h ▸ kz⟩
    by_contra off
    obtain ⟨v, hv⟩ := homogeneousQuadricRadicalLine F irr Q form _ _ nonzero (radical k kz) (radical l lz)
    have bad := congrFun (congrArg f hv) l
    have atL : (Pi.single k 1 : W) l = 0 := by simp [off]
    have zero : (1:ℂ) = 0 := by
      simpa only [f.apply_symm_apply, f.map_smul, Pi.single_eq_same, Pi.smul_apply,
        atL, smul_zero] using bad
    exact one_ne_zero zero
  let π := Equiv.swap (2 : Fin 4) k
  let b : W := a ∘ π
  let g := permuteCoordinates π
  have reindex (x : W) : QuadraticMap.weightedSumSquares ℂ b (g x) = S x := by
    simp only [S, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, ← pow_two]
    exact Equiv.sum_comp π (fun i => a i*(x i)^2)
  let u := QuadraticForm.isometryEquivSumSquares b
  have weights (i : Fin 4) : (if b i = 0 then 0 else 1 : ℂ) = if i = 2 then 0 else 1 := by
    have z : b i = 0 ↔ i = 2 := (uniquely (π i)).trans
      (show π i = k ↔ i = 2 from by rw [← show π 2 = k by simp [π], π.injective.eq_iff])
    rw [if_congr z rfl rfl]
  refine ⟨0, ((f.trans g).trans u.toLinearEquiv).trans coneCoordinates, fun x => ?_⟩
  change quadricChartForm 0 (coneCoordinates (u (g (f x)))) = Q x
  rw [coneCoordinatesValue]
  exact (congrArg (fun w => QuadraticMap.weightedSumSquares ℂ w (u (g (f x))))
    (funext weights).symm).trans ((u.map_app _).trans ((reindex _).trans (same _)))

end
end SquareFreeQuintic
