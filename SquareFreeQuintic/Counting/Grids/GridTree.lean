/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.DirectionCharts

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
noncomputable section

/-- All occupied cells on a fixed pair of maximal-axis charts with J ≥ X^j. The
points may be any selection satisfying, including a smaller half-open layer. -/
def incidenceGridLayer {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C : ℝ}
    (s : Finset (PairedDirectionPoint A B θ C)) (M : ℕ) (X w j : ℝ) :
    Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := by
  classical
  let points := s.filter fun a => 0 ≤ a.z ∧ a.z ≤ 1/(M : ℝ) ∧
    X^j ≤ gridLayerRatio M X (4*w) (directionGridCell M a.left) (directionGridCell M a.right)
  exact occupiedGridPairs M points PairedDirectionPoint.left PairedDirectionPoint.right

/-- For the balanced incidence equation on an entire pair of charts, summing
over every square-root patch. One constant works for all finite samples. -/
theorem incidenceGridLayerEstimate (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (θ : Fin 5 → ℂ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : Finset (PairedDirectionPoint A B θ C)) (M : ℕ)
      (X w j : ℝ), 1 < X → 0 < w → 0 ≤ j → j ≤ 4*w/5 → M.Prime →
      X^w < M → (M : ℝ) ≤ 2*X^w → ((incidenceGridLayer s M X w j).card : ℝ) ≤ D*X^(4*w-5*j) := by
  classical
  obtain ⟨K,partners⟩ := incidenceGridPartners A B hA hB θ C hC
  obtain ⟨D,hD,estimate⟩ := pairedGridLayerEstimate K
  let Color := Fin 5 → Bool × Bool
  let color (p : PairedDirectionPoint A B θ C) : Color :=
    fun i => directionQuadrant (directionRatios A (integralDirection p.left) i)
  refine ⟨(Fintype.card Color : ℝ)*D, by dsimp [Color]; positivity,?_⟩
  intro s M X w j hX hw hj top prime lower upper
  let points := s.filter fun a => 0 ≤ a.z ∧ a.z ≤ 1/(M : ℝ) ∧
    X^j ≤ gridLayerRatio M X (4*w) (directionGridCell M a.left) (directionGridCell M a.right)
  let patch (k : Color) := points.filter (fun a => color a = k)
  let boxes (k : Color) := occupiedGridPairs M (patch k) PairedDirectionPoint.left PairedDirectionPoint.right
  have cover : incidenceGridLayer s M X w j ⊆ univ.biUnion boxes := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨color a,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨ha,rfl⟩)⟩
  have bound (k : Color) : ((boxes k).card : ℝ) ≤ D*X^(4*w-5*j) := by
    have incl : patch k ⊆ points := filter_subset _ _
    obtain ⟨xy,yx⟩ := partners (patch k) id M prime.pos (fun a ha =>
      ⟨(mem_filter.mp (incl ha)).2.1,(mem_filter.mp (incl ha)).2.2.1⟩) (by
      intro a ha b hb i
      exact congrFun ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) i)
    exact estimate (patch k) _ _ X w j M hX hw hj top prime lower upper (fun a _ => a.leftBalance.axis)
      (fun a _ => a.rightBalance.axis) xy yx (fun a ha => (mem_filter.mp (incl ha)).2.2.2)
  calc
    _ ≤ ∑ k : Color, ((boxes k).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _k : Color, D*X^(4*w-5*j) := sum_le_sum (fun k _ => bound k)
    _ = _ := by simp [mul_assoc]

/-- On one chart. The initial level counts actual occupied grid pairs; only
the estimates for the five subsequent levels are supplied by the tree. -/
theorem countTreeOfIncidenceGrid (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (θ : Fin 5 → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (w j : ℝ) (hw : 0 < w) (hj : 0 ≤ j) (top : j ≤ 4*w/5)
    (ρ : Fin 5 → ℝ) (N : ℕ → ℝ → ℕ)
    (initial : ∀ᶠ X : ℝ in atTop, ∃ M : ℕ, ∃ s : Finset (PairedDirectionPoint A B θ C),
      M.Prime ∧ X^w < M ∧ (M : ℝ) ≤ 2*X^w ∧ N 5 X ≤ (incidenceGridLayer s M X w j).card)
    (levels : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ i : Fin 5,
      let next := if h : i.val+1 < 5 then cumulativeExponent ρ ⟨i.val+1,h⟩ else 0
      (N i.val X : ℝ) ≤ N (i.val+1) X * D * X^(((i.val : ℝ)+1)*(cumulativeExponent ρ i-next)+ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      (N 0 X : ℝ) ≤ D*X^(layerBudget (4*w) j ρ+ε) := by
  apply countTreeBudget _ _ _ _ _ levels
  obtain ⟨D,hD,estimate⟩ := incidenceGridLayerEstimate A B hA hB θ C hC
  refine ⟨D,hD,?_⟩
  filter_upwards [initial,eventually_gt_atTop (1 : ℝ)] with X data hX
  obtain ⟨M,s,prime,lo,hi,sub⟩ := data
  exact (Nat.cast_le.mpr sub).trans (estimate s M X w j hX hw hj top prime lo hi)

end
end SquareFreeQuintic
