/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.PatchCover

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

private theorem obstruction_size (e k : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    let m := (e+8).choose 8
    T*(k.factorial*((m : ℝ)*(e*integralKernelHeight m (T^e))*T^e)^k) ≤
      minorSizeConstant 8 e k * T^(minorSizeExponent 8 e k + 1) := by
  intro m
  have ht := zero_le_one.trans hT
  have estimate : (m : ℝ)*(e*integralKernelHeight m (T^e))*T^e ≤
      ((m : ℝ)*e*kernelHeightConstant m)*T^(2*e*(m+1)+e) := calc
    _ ≤ (m : ℝ)*(e*(kernelHeightConstant m*T^(2*e*(m+1))))*T^e := by
      gcongr
      exact kernel_height_pow_bound m e T hT
    _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ T*(k.factorial*(((m : ℝ)*e*kernelHeightConstant m)*T^(2*e*(m+1)+e))^k) := by
      gcongr
      · unfold integralKernelHeight; positivity
    _ = _ := by
      simp only [minorSizeConstant,minorSizeExponent,mul_pow,pow_succ,pow_mul,m]
      ring

/-- Uniform integer obstruction on every smooth piece in the bounded
projective chart cover. Constants depend only on D, including for moving
components over a characteristic-zero extension of the rationals. -/
theorem boundedGridPatchObstruction (D : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ B : ℕ, ∀ {K : Type} [Field K] [CharZero K]
      (I : Ideal (MvPolynomial (Fin 8) K)) (P : IntegerPatch 8)
      (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) (u : PrimitiveGridBlock × PrimitiveGridBlock)
      (H : ℝ), 1 ≤ H → P.Bounded D (H^2) → P.On I → onGridPatch vars a b I P u →
      u.1.val a ≠ 0 → u.2.val b ≠ 0 →
      (∀ j, |(u.1.val j : ℝ)| ≤ H ∧ |(u.2.val j : ℝ)| ≤ H) →
      ∃ v : ℤ, v ≠ 0 ∧ |(v : ℝ)| ≤ C*H^B ∧
        ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ v → gridResidueVector p u.1 a ≠ 0 ∧ gridResidueVector p u.2 b ≠ 0 ∧
          (∀ i, eval (gridAffineRatios vars a b u) (MvPolynomial.map (Int.castRingHom (ZMod p)) (P.equations i)) = 0) ∧
          (gridChartJacobian P.equations Subtype.val (gridAffineRatios (F := ZMod p) vars a b u)).det ≠ 0 := by
  let J := Fin (D+1) × Fin 9
  let c (j : J) := minorSizeConstant 8 j.1.val j.2.val
  let bnd (j : J) := 2*(minorSizeExponent 8 j.1.val j.2.val+1)
  let C := 1+∑ j, c j
  have nonneg (j : J) : 0 ≤ c j := minorSizeConstant_nonneg .. 
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg (fun j _ => nonneg j))
  refine ⟨C,hC,∑ j, bnd j,?_⟩
  intro K _ _ I P vars a b u H hH bounded onI hit ha hb coord
  obtain ⟨e,he,deg,coeff⟩ := bounded
  let k := Fintype.card ↥(P.freeᶜ)
  have hk : k ≤ 8 := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin 8 => i ∈ P.freeᶜ)
  let j : J := (⟨e,by omega⟩,⟨k,by omega⟩)
  have c_le : c j ≤ C := (single_le_sum (fun j _ => nonneg j) (mem_univ j)).trans (by dsimp [C]; linarith)
  have degree_le : bnd j ≤ ∑ l, bnd l := single_le_sum (fun l _ => Nat.zero_le _) (mem_univ j)
  let z := gridAffineRatios (F := K) vars a b u
  have eqn : (gridChartJacobian P.equations Subtype.val z).det = eval z (MvPolynomial.map (Int.castRingHom K) P.minor) := by
    rw [map_integer_minor]
    exact ((eval z).map_det (fun i j : ↥(P.freeᶜ) => pderiv j.val (MvPolynomial.map (Int.castRingHom K) (P.equations i)))).symm
  obtain ⟨v,nz,size,good⟩ := gridPatchIntegerObstruction P.equations Subtype.val vars a b u ⟨ha,hb⟩ e deg H _
    hH (by unfold integralKernelHeight; positivity) coord coeff (fun i => hit.1 _ (onI.2.1 i)) (eqn ▸ hit.2)
  refine ⟨v,nz,size.trans ?_,good⟩
  apply (obstruction_size e k (H^2) (one_le_pow₀ hH)).trans
  rw [← pow_mul]
  exact mul_le_mul c_le (pow_le_pow_right₀ hH degree_le) (by positivity) (zero_le_one.trans hC)

end
end SquareFreeQuintic
