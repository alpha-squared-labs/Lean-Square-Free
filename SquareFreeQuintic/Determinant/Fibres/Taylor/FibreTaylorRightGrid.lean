/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.CofactorTaylorCoordinates
public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorDeterminant
public import SquareFreeQuintic.Determinant.Taylor.PairedTaylorDeterminant
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The determinant bound on the original evaluation columns above a cofactor base. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix Metric MvPolynomial OAI.QuarticPowerFree
open scoped Classical Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Option (Fin 4)

private theorem scaledTaylorPower {X K : ℝ} (hx : 0 < X) (hk : 0 < K) (r w : ℝ) :
    (r*K^w)*X^(-w) = r*(X/K)^(-w) := by
  rw [Real.div_rpow hx.le hk.le,Real.rpow_neg hk.le,div_inv_eq_mul]
  ring

/-- At large scale, the two cells select the square-root branch and put
the actual time and right offsets in the weighted Taylor polydisc. -/
theorem cofactorTaylorCellBox {A B : Matrix (Fin 5) (Fin 5) ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (r w : ℝ) (hr : 0 < r) (hw : 0 < w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : ℝ) (M : ℕ), K ≤ X → X^w ≤ (M:ℝ) →
      ∀ base p : PairedDirectionPoint A B θ C₀,
        directionGridCell M p.left = directionGridCell M base.left →
        directionGridCell M p.right = directionGridCell M base.right → 0 ≤ p.z → p.z ≤ 1/X →
        let z := fibreTaylorVariables (directionRatios B (integralDirection base.right))
          (directionRatios B (integralDirection p.right)) 0 p.z
        (∀ v, ‖z v‖ ≤ r*(X/K)^(-Option.elim' 1 (fun _ : Fin 4 => w) v)) ∧
        ∀ i, dist (directionRatios A (integralDirection p.left) i)
          (directionRatios A (integralDirection base.left) i) ≤ 1/(4*C₀) := by
  obtain ⟨L,hL,leftDist⟩ := balancedDirectionDistances A hA C₀ hC
  obtain ⟨U,hU,rightDist⟩ := balancedDirectionDistances B hB C₀ hC
  have lim : Tendsto (fun X : ℝ => L*X^(-w)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hw).const_mul L
  obtain ⟨X₀,shrink⟩ := eventually_atTop.mp (lim.eventually_lt_const (by positivity : 0 < 1/(4*C₀)))
  have time := (Tendsto.const_mul_atTop hr (tendsto_id (α := ℝ))).eventually_ge_atTop 1
  have space := (Tendsto.const_mul_atTop hr (tendsto_rpow_atTop hw)).eventually_ge_atTop U
  have permissible : ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ X₀ ≤ K ∧ 1 ≤ r*K ∧ U ≤ r*K^w := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop X₀,time,space] with K hK h₀ ht hs
    exact ⟨hK,h₀,ht,hs⟩
  obtain ⟨K,hK,h₀,ht,hs⟩ := permissible.exists
  refine ⟨K,hK,?_⟩
  intro X M hX mesh base p lcell rcell hz₀ hz₁ z
  have kp := zero_lt_one.trans_le hK
  have xp := kp.trans_le hX
  have mpos : 0 < M := by exact_mod_cast (Real.rpow_pos_of_pos xp w).trans_le mesh
  have dcell (x y : Fin 4 → ℝ) (same : directionGridCell M x = directionGridCell M y) : dist x y ≤ X^(-w) := by
    rw [Real.rpow_neg xp.le,←one_div]
    exact (scaledCellDistance mpos x y same).trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos xp w) mesh)
  constructor
  · intro v
    cases v with
    | none =>
      change ‖(p.z:ℂ)‖ ≤ r*(X/K)^(-(1:ℝ))
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz₀,← scaledTaylorPower xp kp]
      have ht' : 1 ≤ r*K^(1:ℝ) := by simpa only [Real.rpow_one] using ht
      exact (hz₁.trans_eq (by rw [Real.rpow_neg_one,one_div])).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg xp.le _) ht')
    | some j =>
      change ‖z (some j)‖ ≤ r*(X/K)^(-w)
      have offset : z (some j) = directionRatios B (integralDirection p.right) j.succ-
          directionRatios B (integralDirection base.right) j.succ :=
        balancedTaylorVariables_some hC p.rightBalance base.rightBalance p.z j
      rw [offset,←dist_eq_norm,← scaledTaylorPower xp kp]
      have dd := (rightDist _ _ p.rightBalance base.rightBalance).1
      exact ((dist_le_pi_dist _ _ _).trans (dd.trans (mul_le_mul_of_nonneg_left
        (dcell _ _ rcell) (zero_le_one.trans hU)))).trans (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg xp.le _))
  · intro i
    have dd := (leftDist _ _ p.leftBalance base.leftBalance).1
    exact ((dist_le_pi_dist _ _ _).trans (dd.trans (mul_le_mul_of_nonneg_left
      (dcell _ _ lcell) (zero_le_one.trans hL)))).trans (shrink X (h₀.trans hX)).le

/-- Use the right chart series on one common square-root branch. The scale
depends on the chart and its radius, so it can precede the saving. -/
theorem fibreTaylorRightGridDeterminant {A B : Matrix (Fin 5) (Fin 5) ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (I : ℕ → Ideal A₅)
    (base : ℕ → PairedDirectionPoint A B θ C₀) (w : ℝ) (hw : 0 < w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (saving : ℕ → ℝ),
      FibreTaylorAnalyticBound I (fun n => directionRatios B (integralDirection (base n).right)) 0 w saving →
      ∀ {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ),
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ∀ (X : ℝ) (M : ℕ), K ≤ X → X^w ≤ (M:ℝ) → ∀ pts : Fin ℓ → PairedDirectionPoint A B θ C₀,
          (∀ k, directionGridCell M (pts k).left = directionGridCell M (base n).left) →
          (∀ k, directionGridCell M (pts k).right = directionGridCell M (base n).right) →
          (∀ k, 0 ≤ (pts k).z ∧ (pts k).z ≤ 1/X) →
          (∀ k F, F ∈ I n → eval (directionRatios B (integralDirection (pts k).right)) F = 0) →
          ‖(Matrix.of fun k j => pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j)).det‖ ≤ C*X^(-saving ℓ) := by
  let o n := directionRatios B (integralDirection (base n).right)
  obtain ⟨r,H,hr,hH,chart⟩ := cofactorTaylorCoordinateSeries (A := A) (B := B) θ C₀ hC
  obtain ⟨K,hK,cell⟩ := cofactorTaylorCellBox hA hB (θ := θ) hC r w hr hw
  have kp := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro saving estimate ℓ P
  let R : V → ℝ := fun _ => r
  choose H' hH' substitute using fun j => taylorSeriesPolynomial (P j) R (fun _ => hr.le) H hH
  let H₀ := ∑ j, H' j
  have hH₀ : 0 ≤ H₀ := sum_nonneg fun j _ => hH' j
  obtain ⟨C,hC',tail⟩ := estimate ℓ R (fun _ => hr) H₀ hH₀
  let gain := saving ℓ
  refine ⟨C*K^gain,mul_pos hC' (Real.rpow_pos_of_pos kp _),tail.mono (fun n large => ?_)⟩
  intro X M hX mesh pts lcell rcell times points
  have xp := kp.trans_le hX
  have scale : 1 ≤ X/K := (le_div_iff₀ kp).mpr (by simpa only [one_mul] using hX)
  let x (k : Fin ℓ) := directionRatios B (integralDirection (pts k).right)
  let t (k : Fin ℓ) := ((pts k).z : ℂ)
  let z (k : Fin ℓ) := fibreTaylorVariables (o n) (x k) 0 (t k)
  have atPoint (k : Fin ℓ) := cell X M hX mesh (base n) (pts k) (lcell k) (rcell k) (times k).1 (times k).2
  have unweighted (k : Fin ℓ) (j : V) : ‖z k j‖ ≤ R j := by
    have nonneg : 0 ≤ Option.elim' 1 (fun _ : Fin 4 => w) j := by cases j <;> simp [hw.le]
    exact ((atPoint k).1 j).trans (mul_le_of_le_one_right hr.le
      (Real.rpow_le_one_of_one_le_of_nonpos scale (neg_nonpos.mpr nonneg)))
  obtain ⟨U,coordinates,coordinateValue⟩ := chart (base n)
  let G (j : Fin ℓ) := eval₂ MvPowerSeries.C U (P j)
  have columns (j : Fin ℓ) : Summable (taylorMajorant (G j) R) ∧ (∑' m, taylorMajorant (G j) R m) ≤ H₀ :=
    ⟨(substitute j U coordinates).1,(substitute j U coordinates).2.1.trans
      (single_le_sum (fun b _ => hH' b) (mem_univ j))⟩
  have entry (k j) : (∑' m, taylorTerm (G j) (z k) m) = pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j) := by
    rw [(substitute j U coordinates).2.2 (z k) (unweighted k)]
    exact congrArg (fun y => eval y (P j)) (funext (coordinateValue (pts k) (unweighted k) (atPoint k).2))
  have pivot (k : Fin ℓ) : x k 0 ≠ 0 := by
    have one := balancedDirectionRatioZero hC (pts k).rightBalance
    exact one.trans_ne one_ne_zero
  have analytic := large (X/K) scale G columns t x pivot points (fun k => (atPoint k).1)
  have eqn : (Matrix.of fun k j => pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j)) =
      (Matrix.of fun k j => ∑' m, taylorTerm (G j) (z k) m) := Matrix.ext (fun k j => (entry k j).symm)
  rw [eqn]
  exact analytic.trans_eq ((scaledTaylorPower xp kp C gain).symm)


/-- For a moving cofactor surface, the actual normalized evaluation
matrix has the archimedean saving. The original column polynomials
are substituted into one common branch for each paired grid cell. -/
theorem fibreCentreLimitRightGridDeterminant {A B : Matrix (Fin 5) (Fin 5) ℂ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (I : ℕ → Ideal A₅)
    (base : ℕ → PairedDirectionPoint A B θ C₀) (c : Fin 5 → ℂ)
    (lim : ∀ j, Tendsto (fun n => directionRatios B (integralDirection (base n).right) j) atTop (𝓝 (c j)))
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n)
    {Q : MvPolynomial FibreCentrePluckerIndex ℂ} {e : ℕ} {m : Fin 5 → Fin 2 → ℕ}
    (dim : affineDimension (fibreCentreCoefficientIdeal I) = 3)
    (bound : fibreCentreSchemeCentreBound (fibreCentreCoefficientIdeal I) Q e m) (w : ℝ) (hw : 0 < w) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ mo : ℕ, mo ≤ e ∧ (e < ∑ j, ∑ a, m a j → mo ≤ e-1) ∧ ∀ ε : ℝ, 0 < ε →
      let d := ((mo:ℝ)+ε)/(6*w^2)
      ∃ W : ℝ, 0 ≤ W ∧ ∀ {ℓ : ℕ} (P : Fin ℓ → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ),
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ∀ (X : ℝ) (M : ℕ), K ≤ X → X^w ≤ (M:ℝ) → ∀ pts : Fin ℓ → PairedDirectionPoint A B θ C₀,
          (∀ k, directionGridCell M (pts k).left = directionGridCell M (base n).left) →
          (∀ k, directionGridCell M (pts k).right = directionGridCell M (base n).right) →
          (∀ k, 0 ≤ (pts k).z ∧ (pts k).z ≤ 1/X) →
          (∀ k F, F ∈ I n → eval (directionRatios B (integralDirection (pts k).right)) F = 0) →
          ‖(Matrix.of fun k j => pairedTaylorValue (pts k) (Function.Embedding.refl _) (P j)).det‖ ≤
            C*X^(-((d⁻¹)^(1/3:ℝ)*(ℓ:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(ℓ:ℝ)*(W+2))) := by
  have unit (j) : c j ≠ 0 := by
    have low := ge_of_tendsto (lim j).norm (Eventually.of_forall (fun n => (balancedRatioBounds hC (base n).rightBalance j).1))
    exact norm_pos_iff.mp ((by positivity : 0 < 1/C₀^2).trans_le low)
  obtain ⟨mo,hm,strict,det⟩ := fibreCentreLimitTaylorDeterminant I _ c 0 lim unit hom dim bound w hw
  obtain ⟨K,hK,grid⟩ := fibreTaylorRightGridDeterminant hA hB hC I base w hw
  refine ⟨K,hK,mo,hm,strict,fun ε ep => ?_⟩
  intro d
  obtain ⟨W,hW,estimate⟩ := det ε ep
  exact ⟨W,hW,grid _ estimate⟩

end
end SquareFreeQuintic
