/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverSmallDegree
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneWindowModels
import Mathlib.Tactic

/-! Apply the low and middle window comparisons to the actual plane double cover. -/

@[expose] public section
namespace SquareFreeQuintic

noncomputable section

private theorem planeCoverVolumeEq (d : ℕ → ℕ) (left : d 0 = 2) :
    mixedVolume 2 d = mixedVolume 2 (middleModelDegree 2 (d 1) (d 2)) := by
  funext A B
  norm_num [mixedVolume,Finset.sum_range_succ,middleModelDegree,List.getD,left]

/-- In the low window the actual plane double cover with paired left
degree two satisfies the volume, filtration and prime product comparisons. -/
theorem planeDoubleCoverLowBudget {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (left : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {P : BiPoly 3} (row : sectionEquation D I P 2 2) (η : ℝ) (upper : η ≤ 1.2501) :
    let V := mixedVolume 2 d
    let t : ℝ := 3/10
    let w : ℝ := 0.15605
    179/25 ≤ V 1 t ∧ 1/10 ≤ filtrationMean V t ∧
      jointThreshold 2 (V 1 t) ((η+t*(5-2*η))/5) (1-6*w) (filtrationMean V t) w (7*w) < 0.0837 := by
  dsimp only
  rw [planeCoverVolumeEq d left]
  obtain ⟨_,hD,hM⟩ := planeDoubleCoverIntersectionBounds D full mixed left plane I row
  exact planeCoverLowQuadraticBudget (d 1) (d 2) (hM (by decide)) hD η upper

/-- The high-left-degree plane double cover uses the fixed ray (4,1).
The growth rate under a common increment of both short heights is
strictly smaller than the unit growth of the prime exponent. -/
theorem planeDoubleCoverLowTiltFixedRay {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (left : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) (high : 3 ≤ l) :
    55/8 ≤ mixedVolume 2 d 1 (1/4) ∧ shortLatticeThreshold 2 d 1 1 (1/4) < 1 ∧
      ∀ η j : ℝ, 1 ≤ η → η ≤ 1.2501 → 0 ≤ j →
      shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
        (leftWindowGridWeight (5-2*η)+j) (1/4) + 0.000001 ≤ lowWindowLayerExponents η j 1 := by
  obtain ⟨basic,right,small⟩ := planeDoubleCoverIntersectionBounds D full mixed left plane I row
  have middle : 9 ≤ d 1 := by
    by_cases h : l ≤ 7
    · exact (show 9 ≤ l+6 by omega).trans (small h)
    · omega
  have rightDegree : 6 ≤ d 2 := by omega
  let M := middleModelDegree 2 (d 1) (d 2)
  let B : ℝ := 2+2*(d 1:ℝ)*(1/4)+(d 2:ℝ)*(1/4)^2
  have vol : mixedVolume 2 d = mixedVolume 2 M := planeCoverVolumeEq d left
  have eqn : mixedVolume 2 M 1 (1/4) = B := by
    rw [middleModelVolume]
    simp [B]
  have lower : 55/8 ≤ B := by
    dsimp [B]
    linarith [show (9:ℝ) ≤ d 1 by exact_mod_cast middle,show (6:ℝ) ≤ d 2 by exact_mod_cast rightDegree]
  have bp : 0 < B := lt_of_lt_of_le (by norm_num) lower
  have threshold (u v : ℝ) : shortLatticeThreshold 2 d u v (1/4) =
      shortLatticeThreshold 2 M u v (1/4) := by simp only [shortLatticeThreshold,vol]
  refine ⟨by rw [vol,eqn]; exact lower,?_,?_⟩
  · have mean : (1/4:ℝ)/3 ≤ filtrationMean (mixedVolume 2 M) (1/4) := by
      change _ ≤ filtrationMean (mixedVolume 2 (middleModelDegree 2 (d 1) (d 2))) (1/4)
      rw [middleModelFiltrationMean _ _ _ _ (by norm_num) bp.ne']
      apply le_add_of_nonneg_right
      norm_num
      positivity
    have sq : (3:ℝ)/2 < Real.sqrt B := by
      nlinarith [Real.sq_sqrt bp.le,Real.sqrt_nonneg B]
    rw [threshold,shortLatticeThreshold,eqn]
    simp only [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr bp)).mpr
    linarith
  · intro η j lo hi hj
    rw [threshold]
    exact lowSurfaceTiltedBudgetAt 2 (d 1) (d 2) _ η j lo hi hj
      (Or.inr ⟨rfl,Or.inr ⟨le_rfl,middle,rightDegree⟩⟩)

/-- The other low-window plane double covers satisfy
the tilted comparison on every short-grid layer. -/
theorem planeDoubleCoverLowTiltBudget {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (left : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) (high : 3 ≤ l)
    (η j : ℝ) (lo : 1 ≤ η) (hi : η ≤ 1.2501) (hj : 0 ≤ j) :
    ∃ t : ℝ, (t=1/6 ∨ t=1/4) ∧ shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
      (leftWindowGridWeight (5-2*η)+j) t + 0.000001 ≤ lowWindowLayerExponents η j 1 := by
  exact ⟨1/4,Or.inr rfl,(planeDoubleCoverLowTiltFixedRay D full mixed left plane I row high).2.2 η j lo hi hj⟩

/-- The three middle window comparisons for the actual plane double cover.
The horizontal mixed degree is at least 62 for all remaining λ≥5. -/
theorem planeDoubleCoverMiddleBudgets {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (left : d 0 = 2) (plane : projectedDegree D.a 2 1) (I : Fin 3 ↪ Fin 5)
    {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 2) :
    let V := mixedVolume 2 d
    let w : ℝ := 0.15605
    let cost := fun z D => jointThreshold 2 (V 1 (1/2)) (1/2) (1-z*w) (filtrationMean V (1/2)) w (D*w)
    (l=2 → 11≤V 1 (1/2) ∧ cost 6 7 < 0.0837) ∧
    (l=3 → 25/2≤V 1 (1/2) ∧ cost 6 9 < 0.0837) ∧
    (l=4 → 14≤V 1 (1/2) ∧ cost 5 10 < 0.0837) ∧
    (5≤l → 62≤V 2 1) := by
  dsimp only
  rw [planeCoverVolumeEq d left]
  obtain ⟨hm,hr,small⟩ := planeDoubleCoverIntersectionBounds D full mixed left plane I row
  obtain ⟨two,three,four,large⟩ := planeCoverSurfaceBudgets l (d 1) (d 2) hr hm small
  refine ⟨two,three,four,fun hl => ?_⟩
  rw [middleModelVolume]
  have bound : (62:ℝ) ≤ 8+4*(d 1:ℝ)+(d 2:ℝ) := by
    exact_mod_cast (show 62 ≤ 8+4*d 1+d 2 from large hl)
  calc
    (62:ℝ) ≤ 8+4*(d 1:ℝ)+(d 2:ℝ) := bound
    _ = _ := by push_cast; ring

end
end SquareFreeQuintic
