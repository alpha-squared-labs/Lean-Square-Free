/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.GridBlockShortColumns
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-! The archimedean bound on the original one-block determinant. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix MvPolynomial Filter
open scoped NumberField
noncomputable section

/-- The entries are exactly images of integers in the coefficient field.
Taking the field norm raises the absolute integer determinant to the
field degree. The bound uses the short coordinates of the original rows. -/
theorem gridBlockShortNorm {K : Type*} [Field K] [NumberField K] {D ℓ : ℕ}
    (L : Matrix (Fin 5) (Fin 5) ℤ) (pts : Fin ℓ → PrimitiveGridBlock) (content : Fin ℓ → ℤ)
    (e : Fin ℓ → Fin 5 → ℕ) (deg : ∀ j, (∑ k, e j k) = D) (H : ℝ) (_hH : 0 ≤ H) :
    let x (i : Fin ℓ) (k : Fin 5) := content i * (pts i).val k
    let P (j : Fin ℓ) := gridBlockShortColumn (L.map (Int.castRingHom (𝓞 K))) (e j)
    (∀ i k, |(L.mulVec (x i) k : ℝ)| ≤ H) →
    ((Algebra.norm ℤ (gridBlockSectionMatrix pts content P).det).natAbs : ℝ) ≤
      (((ℓ:ℝ)*H^D)^ℓ)^(Module.finrank ℚ K) := by
  classical
  intro x P height
  let N : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of fun i j => ∏ k, (L.mulVec (x i) k)^e j k
  let φ : ℤ →+* 𝓞 K := Int.castRingHom (𝓞 K)
  have entries : φ.mapMatrix N = gridBlockSectionMatrix pts content P := by
    apply Matrix.ext
    intro i j
    change φ (∏ k, (L.mulVec (x i) k)^e j k) = eval (fun k => φ (x i k)) (P j)
    change _ = eval _ (gridBlockShortColumn (L.map φ) _)
    rw [← gridBlockShortColumnMap,← eval₂_eq_eval_map,gridBlockShortColumnEval,map_prod]
    apply prod_congr rfl
    intro k _
    rw [map_pow,φ.map_mulVec]
    rfl
  let real : ℤ →+* ℝ := Int.castRingHom ℝ
  let M := real.mapMatrix N
  have det : (N.det : ℝ) = M.det := real.map_det N
  have value (i j : Fin ℓ) : |M i j| ≤ H^D := by
    change |((∏ k, (L.mulVec (x i) k)^e j k : ℤ) : ℝ)| ≤ H^D
    push_cast
    rw [Finset.abs_prod]
    simp only [abs_pow]
    calc
      _ ≤ ∏ k, H^(e j k) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun k _ => pow_le_pow_left₀ (abs_nonneg _) (height i k) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum,deg j]
  have upper : |M.det| ≤ ((ℓ:ℝ)*H^D)^ℓ := by
    refine (Matrix.abs_det_le_prod_sum_abs M).trans ?_
    have bound (i : Fin ℓ) : ∑ j, |M i j| ≤ (ℓ:ℝ)*H^D := by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (sum_le_sum (s := univ) (fun j _ => value i j))
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun j _ => abs_nonneg (M i j)) (fun i _ => bound i))
  have norm : ((Algebra.norm ℤ (gridBlockSectionMatrix pts content P).det).natAbs : ℝ) =
      |M.det|^(Module.finrank ℚ K) := by
    rw [← entries,← RingHom.map_det,show φ N.det = algebraMap ℤ (𝓞 K) N.det from rfl,
      Algebra.norm_algebraMap,NumberField.RingOfIntegers.rank,Int.natAbs_pow,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,det]
  rw [norm]
  exact pow_le_pow_left₀ (abs_nonneg _) upper _

/-- A positive gap in the finite-degree exponents absorbs the archimedean
constant. The starting scale is independent of L, the samples and the
varying height and prime exponents. -/
theorem gridBlockShortNormMargin {K : Type*} [Field K] [NumberField K]
    (D ℓ k : ℕ) (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ u ρ : ℝ, (ℓ:ℝ)*D*u+δ ≤ ρ*monomialWeight k ℓ →
      ∀ Q : ℕ, X^ρ ≤ (Q:ℝ) →
      ∀ (L : Matrix (Fin 5) (Fin 5) ℤ) (pts : Fin ℓ → PrimitiveGridBlock) (content : Fin ℓ → ℤ)
        (e : Fin ℓ → Fin 5 → ℕ), (∀ j, (∑ a, e j a) = D) →
      (∀ i a, |(L.mulVec (fun b => content i*(pts i).val b) a : ℝ)| ≤ C*X^u) →
      (Algebra.norm ℤ (gridBlockSectionMatrix pts content (fun j =>
        gridBlockShortColumn (L.map (Int.castRingHom (𝓞 K))) (e j))).det).natAbs <
        Q^(Module.finrank ℚ K * monomialWeight k ℓ) := by
  let B := ((ℓ:ℝ)*C^D)^ℓ
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop hδ).eventually_gt_atTop B] with
    X hx absorb u ρ margin Q product L pts content e deg height
  have xp : 0 < X := zero_lt_one.trans hx
  have rank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have estimate := gridBlockShortNorm (K := K) L pts content e deg (C*X^u) (by positivity) height
  have strict : ((ℓ:ℝ)*(C*X^u)^D)^ℓ < (Q:ℝ)^monomialWeight k ℓ := by
    calc
      _ = B*((X^u)^D)^ℓ := by rw [mul_pow C (X^u),← mul_assoc,mul_pow]
      _ = B*X^((ℓ:ℝ)*D*u) := by
        rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_mul xp.le]
        have he : u * ((D*ℓ:ℕ):ℝ) = (ℓ:ℝ)*D*u := by push_cast; ring
        rw [he]
      _ < X^δ * X^((ℓ:ℝ)*D*u) := mul_lt_mul_of_pos_right absorb (Real.rpow_pos_of_pos xp _)
      _ = X^((ℓ:ℝ)*D*u+δ) := by rw [add_comm,Real.rpow_add xp]
      _ ≤ X^(ρ*monomialWeight k ℓ) := Real.rpow_le_rpow_of_exponent_le hx.le margin
      _ ≤ _ := by
        rw [Real.rpow_mul xp.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg xp.le _) product _
  have final : ((Algebra.norm ℤ (gridBlockSectionMatrix pts content (fun j =>
      gridBlockShortColumn (L.map (Int.castRingHom (𝓞 K))) (e j))).det).natAbs : ℝ) <
        (Q:ℝ)^(Module.finrank ℚ K * monomialWeight k ℓ) := estimate.trans_lt (by
    rw [Nat.mul_comm (Module.finrank ℚ K),pow_mul]
    exact pow_lt_pow_left₀ strict (by positivity) rank.ne')
  exact_mod_cast final

end
end SquareFreeQuintic
