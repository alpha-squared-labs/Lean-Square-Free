/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Budgets.WindowLayerBudget
public import SquareFreeQuintic.Counting.Windows.Sections.CubicWindowCut
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleWindowMeans
import Mathlib.Analysis.Convex.Function

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The tilted model with its actual short lattice height and
mixed-volume integral. The small buffer is inserted in r₂. -/
def middleTiltedCost (e h d : ℕ) (t α : ℝ) : ℝ :=
  shortLatticeThreshold 2 (middleModelDegree e h d) (leftWindowGridWeight α) (leftWindowGridWeight (5-2*α)) t

/-- The margin KB₀−3C used to compare the model volume with
every larger volume. The numerator C uses exactly the terms. -/
def middleModelDecreaseMargin (e h d : ℕ) (t α : ℝ) : ℝ :=
  let U := leftWindowGridWeight α
  let V := leftWindowGridWeight (5-2*α)
  let S := 2*U+V
  (U+t*V-S*t/3)*((e:ℝ)+2*h*t+d*t^2) -
    3*S*(e*(2/3*t*(1-t)*(1-2*t))+h*(1/3*t^2*(1-2*t)))

/-- The five models tested for each one-sided row. -/
def middleFiveModels (t : ℝ) (P : ℕ → ℕ → ℕ → ℝ → Prop) : Prop :=
  P 3 7 5 t ∧ P 4 5 5 (1/4) ∧ P 2 10 4 (1/3) ∧ P 2 9 12 (1/3) ∧ P 2 8 20 (1/3)

/-- The r₂=r₁ maximum, including all three quadric models. -/
def middleSurfaceExponent (t α : ℝ) : ℝ :=
  let δ : ℝ := 0.000001
  max (max 0.0837 (leftWindowGridWeight α/2+δ))
    (max (max (middleTiltedCost 3 7 5 t α+δ) (middleTiltedCost 4 5 5 (1/4) α+δ))
      (max (middleTiltedCost 2 10 4 (1/3) α+δ)
        (max (middleTiltedCost 2 9 12 (1/3) α+δ) (middleTiltedCost 2 8 20 (1/3) α+δ))))

def middleFiveExponent (t ξ α : ℝ) : ℝ := ambientThreshold t ((α+t*(5-2*α))/5) ξ 0.15605+0.000001

/-- The cumulative third-stage exponent E₃, before comparing it to r₂. -/
def middleCumulativeThree (upper : Bool) (t ξ α : ℝ) : ℝ :=
  max (max (middleFiveExponent t ξ α) 0.061) (middleThreefoldExponent upper α)

/-- The left side for the fixed choices of one half-open parameter
row. Both endpoint choices of adjacent rows can be evaluated. -/
def middleCumulativeBudget (upper : Bool) (t ξ t₂ α : ℝ) : ℝ :=
  let r₅ := middleFiveExponent t ξ α
  4*0.15605+r₅+max r₅ 0.061+middleCumulativeThree upper t ξ α+2*middleSurfaceExponent t₂ α

private theorem affineConvex (f : ℝ → ℝ)
    (h : ∀ x y b : ℝ, f ((1-b)*x+b*y) = (1-b)*f x+b*f y) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b _ _ total
  rw [show a=1-b by linarith]
  exact (h x y b).le

private theorem fiveConvex (t ξ : ℝ) : ConvexOn ℝ Set.univ (middleFiveExponent t ξ) := by
  apply affineConvex
  intro x y b
  dsimp [middleFiveExponent,ambientThreshold]; ring

private theorem threeConvex (upper : Bool) : ConvexOn ℝ Set.univ (middleThreefoldExponent upper) := by
  have term (l : ℕ) (t ξ D : ℝ) : ConvexOn ℝ Set.univ (fun α =>
      jointThreshold 3 (pairedVolume 3 l 1 1 t) ((α+t*(5-2*α))/5) ξ
        (filtrationMean (pairedVolume 3 l 1) t) 0.15605 D + 0.000001) := by
    apply affineConvex; intro x y b
    dsimp [jointThreshold]; ring
  cases upper
  · exact (convexOn_const _ convex_univ).sup (term ..)
  · exact ((convexOn_const _ convex_univ).sup (term ..)).sup (term ..)

private theorem surfaceConvex (t : ℝ) : ConvexOn ℝ Set.univ (middleSurfaceExponent t) := by
  have grid : ConvexOn ℝ Set.univ (fun α => leftWindowGridWeight α/2+0.000001) := by
    apply affineConvex; intro x y b; dsimp [leftWindowGridWeight]; ring
  have cost (e h d : ℕ) (t₀ : ℝ) : ConvexOn ℝ Set.univ (fun α => middleTiltedCost e h d t₀ α+0.000001) := by
    apply affineConvex; intro x y b; dsimp [middleTiltedCost,shortLatticeThreshold,leftWindowGridWeight]; ring
  exact ((convexOn_const _ convex_univ).sup grid).sup
    (((cost 3 7 5 t).sup (cost 4 5 5 (1/4))).sup ((cost 2 10 4 (1/3)).sup
      ((cost 2 9 12 (1/3)).sup (cost 2 8 20 (1/3)))))

/-- For every fixed row, E₃ and the full cumulative budget are convex
in the actual dyadic parameter. Their endpoint maxima bound the closed subinterval. -/
theorem middleWindowEndpointComparison (upper : Bool) (t ξ t₂ lo hi α : ℝ) (hlo : lo ≤ α) (hhi : α ≤ hi) :
    middleCumulativeThree upper t ξ α ≤ max (middleCumulativeThree upper t ξ lo) (middleCumulativeThree upper t ξ hi) ∧
    middleCumulativeBudget upper t ξ t₂ α ≤ max (middleCumulativeBudget upper t ξ t₂ lo) (middleCumulativeBudget upper t ξ t₂ hi) := by
  have four := (fiveConvex t ξ).sup (convexOn_const 0.061 convex_univ)
  have three : ConvexOn ℝ Set.univ (middleCumulativeThree upper t ξ) := four.sup (threeConvex upper)
  have total : ConvexOn ℝ Set.univ (middleCumulativeBudget upper t ξ t₂) := by
    change ConvexOn ℝ Set.univ (fun x => 4*0.15605+middleFiveExponent t ξ x+
      max (middleFiveExponent t ξ x) 0.061+middleCumulativeThree upper t ξ x+2*middleSurfaceExponent t₂ x)
    simp only [two_mul]
    exact ((((convexOn_const (4*0.15605) convex_univ).add (fiveConvex t ξ)).add four).add three).add
      ((surfaceConvex t₂).add (surfaceConvex t₂))
  have seg : α ∈ segment ℝ lo hi := by rw [segment_eq_Icc (hlo.trans hhi)]; exact ⟨hlo,hhi⟩
  exact ⟨three.le_on_segment (Set.mem_univ _) (Set.mem_univ _) seg,total.le_on_segment (Set.mem_univ _) (Set.mem_univ _) seg⟩

end
end SquareFreeQuintic
