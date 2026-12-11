/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldQuadraticWindow
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowThresholdPowers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

open intervalIntegral in
/-- Values for the two threefold birational (2,1) rows. -/
theorem threefoldQuadraticFiltrationMeans :
    filtrationMean (pairedVolume 3 2 1) (1/2) = 1/8 ∧
    filtrationMean (pairedVolume 3 2 1) (3/2) = 57/272 := by
  have low : (fun u : ℝ => pairedVolume 3 2 1 (1-2*u) (1/2-u)) =
      fun u => 20-120*u^1+240*u^2-160*u^3 := by funext u; norm_num [pairedVolume]; ring
  have central : (fun u : ℝ => pairedVolume 3 2 1 (1-2*u) (3/2-u)) =
      fun u => 136-456*u^1+480*u^2-160*u^3 := by funext u; norm_num [pairedVolume]; ring
  constructor <;> unfold filtrationMean
  · rw [min_self,low]
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_sub,integral_add,integral_const_mul,integral_pow,integral_const]
    norm_num [pairedVolume]
  · rw [min_eq_left (by norm_num : (1/2:ℝ) ≤ 3/2),central]
    simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
      [integral_sub,integral_add,integral_const_mul,integral_pow,integral_const]
    norm_num [pairedVolume]

private theorem margin (V h h₀ γ w ρ v d : ℝ) (dp : 0 < d) (wp : 0 < w) (vp : 0 < v) (cp : 0 < ρ+w)
    (cube : v^3 < V) (height : h ≤ h₀) (strict : (4/3)*(h₀-(1-d*w)*γ) < (ρ+w)*v) :
    jointThreshold 3 V h (1-d*w) γ w (d*w) < ρ := by
  have Vp := lt_trans (pow_pos vp 3) cube
  have root : v < V^(1/(3:ℝ)) := by
    rw [one_div,Real.lt_rpow_inv_iff_of_pos vp.le Vp.le (by norm_num)]
    exact_mod_cast cube
  simp only [jointThreshold,Nat.cast_ofNat,sub_sub_cancel]
  rw [div_self (by positivity : d*w ≠ 0),Real.one_rpow,mul_one,sub_lt_iff_lt_add,
    div_lt_iff₀ (Real.rpow_pos_of_pos Vp _)]
  calc
    _ ≤ (4/3)*(h₀-(1-d*w)*γ) := by linarith
    _ < (ρ+w)*v := strict
    _ ≤ _ := mul_le_mul_of_nonneg_left root.le cp.le

/-- The tighter half-ray margins needed by the lower and upper rows.
A proper paired field supplies the factor from two column groups. -/
theorem threefoldQuadraticHalfWindowBudgets (h : ℝ) (cost : h ≤ 1/2+1/50000) :
    jointThreshold 3 (pairedVolume 3 2 1 1 (1/2)) h (1-4*0.15605)
      (filtrationMean (pairedVolume 3 2 1) (1/2)) 0.15605 (4*0.15605) < 0.06725 ∧
    jointThreshold 3 (pairedVolume 3 2 1 1 (1/2)) h (1-5*0.15605)
      (filtrationMean (pairedVolume 3 2 1) (1/2)) 0.15605 (5*0.15605)/(2:ℝ)^(1/(3:ℝ)) < 0.0652 := by
  rw [threefoldQuadraticFiltrationMeans.1]
  constructor
  · have cut := windowThresholdFromPowers 3 (pairedVolume 3 2 1 1 (1/2)) h (1-4*0.15605) (1/8)
      0.15605 (4*0.15605) 1 0.06725 (1/2+1/50000-(1-4*0.15605)/8) 2.71 1 1
    simpa only [Real.one_rpow,div_one] using
      cut (by decide) (by norm_num [pairedVolume]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairedVolume])
        (by norm_num) (by norm_num) (by linarith) (by norm_num)
  · apply windowThresholdFromPowers (cap := 1/2+1/50000-(1-5*0.15605)/8) (v := 2.71) (q := 1) (g := 5/4)
    all_goals norm_num [pairedVolume]
    linarith

/-- The strict numerical thresholds, with the original
coordinate height and the actual filtration mean. -/
theorem threefoldQuadraticWindowBudgets (h : ℝ) :
    (h ≤ 1/2+1/50000 → jointThreshold 3 (pairedVolume 3 2 1 1 (1/2)) h (1-4*0.15605)
      (filtrationMean (pairedVolume 3 2 1) (1/2)) 0.15605 (4*0.15605) < 0.06825) ∧
    (h ≤ (1.4851+(3/2)*2.0302)/5 → jointThreshold 3 (pairedVolume 3 2 1 1 (3/2)) h (1-4*(19/125))
      (filtrationMean (pairedVolume 3 2 1) (3/2)) (19/125) (4*(19/125)) < 0.063975) := by
  constructor <;> intro cost
  · exact (threefoldQuadraticHalfWindowBudgets h cost).1.trans (by norm_num)
  · rw [threefoldQuadraticFiltrationMeans.2]
    exact margin _ _ _ _ _ _ (51/10) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairedVolume]) cost (by norm_num)

/-- In the nonbirational rows the whole threshold is divided by the
cube root of two. The ratio of time weight to contact bound is one. -/
theorem threefoldQuadraticCoverBudgets (h : ℝ) :
    (h ≤ 1/2+1/50000 → jointThreshold 3 (pairedVolume 3 2 1 1 (1/2)) h (1-5*0.15605)
      (filtrationMean (pairedVolume 3 2 1) (1/2)) 0.15605 (5*0.15605)/(2:ℝ)^(1/(3:ℝ)) < 0.06825) ∧
    (h ≤ (1.4851+(3/2)*2.0302)/5 → jointThreshold 3 (pairedVolume 3 2 1 1 (3/2)) h (1-5*(19/125))
      (filtrationMean (pairedVolume 3 2 1) (3/2)) (19/125) (5*(19/125))/(2:ℝ)^(1/(3:ℝ)) < 0.063975) := by
  have root : 5/4 < (2:ℝ)^(1/(3:ℝ)) := by
    rw [one_div,Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  constructor <;> intro cost
  · exact (threefoldQuadraticHalfWindowBudgets h cost).2.trans (by norm_num)
  · rw [threefoldQuadraticFiltrationMeans.2]
    apply (div_lt_iff₀ (by positivity)).mpr
    apply lt_trans (margin _ _ _ _ _ (0.063975*(5/4)) (51/10) 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [pairedVolume]) cost (by norm_num))
    exact mul_lt_mul_of_pos_left root (by norm_num)

/-- A genuine section through every finite integer sample in the chosen
good residue class at the prime-product thresholds, in both windows. -/
theorem threefoldQuadraticWindowCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo w ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let t := (b:ℝ)/a
    let h := (hi+t*(5-2*lo))/5
    ((t=1/2 ∧ w=0.15605 ∧ ρ=0.06825 ∧ h≤1/2+1/50000) ∨
      (t=3/2 ∧ w=19/125 ∧ ρ=0.063975 ∧ h≤(1.4851+(3/2)*2.0302)/5)) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 2 1 →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 3) (k := 5) p base pts) →
      ∀ (M μ n₀ : ℕ) (α₀ β₀ : 𝓞 K), X^w ≤ (M:ℝ) → X ≤ n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right →
      ∀ (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i, X ≤ n i ∧ balancedIntegralInput T θ μ B (n i,α i,β i)) →
      (∀ i, integralGridAxis T (α i) = left ∧ integralGridAxis T (β i) = right) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) left) = directionGridCell M (integralGridDirection T α₀ left)) →
      (∀ i, Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i)) ∈
        zeroLocus ℂ (imageIdeal Z (Function.Embedding.refl _))) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      ∀ (c g : Fin N → ℤ), (∀ i z, c i*(pts i).1.val z = T.coord (α i) (Equiv.swap 0 left z)) →
      (∀ i z, g i*(pts i).2.val z = T.coord (β i) (Equiv.swap 0 right z)) →
      ∃ Q : BiPoly 5, bidegree Q (m*a) (m*b) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0 := by
  intro ref t h row
  have wp : 0 < w := by rcases row with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> norm_num
  have ξp : 0 ≤ 1-4*w := by rcases row with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> norm_num
  have ξ₁ : 1-4*w < 1 := by linarith
  have strict : jointThreshold 3 (pairedVolume 3 2 1 1 t) h (1-4*w) (filtrationMean (pairedVolume 3 2 1) t) w
      (max (4*w) (1-(1-4*w))) < ρ := by
    rw [sub_sub_cancel,max_self]
    rcases row with ⟨val,rfl,rfl,cost⟩ | ⟨val,rfl,rfl,cost⟩
    · rw [val]; exact (threefoldQuadraticWindowBudgets h).1 cost
    · rw [val]; exact (threefoldQuadraticWindowBudgets h).2 cost
  filter_upwards [threefoldQuadraticWindowSection.{u} T θ model bound a b ha hb hi lo (1-4*w) w ρ H J B
    ξp ξ₁ wp hH hJ hB left right I axis j diff] with m cut
  filter_upwards [cut] with X cutX F _ _ Z roots full d mixed bounded P sec
  exact cutX F Z roots full d mixed bounded P sec strict

end
end SquareFreeQuintic
