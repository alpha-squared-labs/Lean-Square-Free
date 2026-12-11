/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Hilbert.PlaneBranchSelfDegree
public import SquareFreeQuintic.Counting.Windows.Surfaces.Plane.PlaneWindowModels

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The exceptional quartic is recognizable from the intrinsic mixed
coefficient alone, independently of the bounded triple used in its model. -/
theorem planeUnitQuarticMixedCriterion (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (m : PlaneBranchPencilModel D) :
    (d 1=6 ↔ m.l=4 ∧ m.v=2) ∧ (d 1=6 → d 2=12) := by
  have h := (planeUnitBranchMixedDegree D full mixed unit m).2
  have self := planeUnitBranchSelfDegree D full mixed unit m
  obtain ⟨_,pencil,_,_,order,low⟩ := planeUnitBranchDegrees D full m
  by_cases small : m.v≤2
  · rw [min_eq_left small] at h self pencil
    omega
  · rw [min_eq_right (by omega : 2 ≤ m.v)] at h self pencil
    omega

/-- The plane rows for the actual branch. The right degree
is obtained from its ordinary affine base powers. The λ=5
row retains the stated range of local orders, and the
horizontal row includes every nonnegative lattice layer. -/
theorem planeUnitBranchWindowRows (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (unit : d 0=1) (m : PlaneBranchPencilModel D) :
    let V := mixedVolume 2 d
    let B := V 1 (1/2)
    let w : ℝ := 0.15605
    let cost := fun z t => jointThreshold 2 B (1/2) (1-z) (filtrationMean V (1/2)) w t
    3 ≤ m.l ∧
      (m.l=3 → 19/2≤B ∧ cost (5*w) (6*w)<0.0837) ∧
      (m.l=4 → 2 ≤ m.v → m.v=2 ∧ B=10 ∧ cost (3/8) (3/8+3*w)<0.0837) ∧
      (m.l=4 → m.v≤1 → 15≤B ∧ cost (6*w) (8*w)<0.0837) ∧
      (m.l=5 → 25/2≤B ∧ ∀ t,0<t → t ≤ max (9*w) (1+3*w) → cost 1 t<0.0837) ∧
      (6 ≤ m.l → 56≤V 2 1 ∧ ∀ η j : ℝ,0≤j →
        shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
          (leftWindowGridWeight (5-2*η)+j) (1/2)<0.0837+j) := by
  intro V B w cost
  obtain ⟨_,pencil,_,_,order,_⟩ := planeUnitBranchDegrees D full m
  have mixedDeg := (planeUnitBranchMixedDegree D full mixed unit m).2
  have selfDeg := planeUnitBranchSelfDegree D full mixed unit m
  have vol : mixedVolume 2 (middleModelDegree 1 (d 1) (d 2))=V := by
    funext a b
    rw [middleModelVolume]
    norm_num [V,mixedVolume,Finset.sum_range_succ,Nat.choose,unit]
  have geom := planeWindowIntersections _ _ _ _ _ pencil m.positive order mixedDeg selfDeg
  have costs := planeWindowFixedBudgets (d 1) (d 2)
  dsimp only at geom costs
  rw [vol] at geom costs
  obtain ⟨low,three,four,small,five,large⟩ := geom
  obtain ⟨cut3,cut4,cut4small,cut5⟩ := costs
  refine ⟨low,fun l => ⟨three l,cut3 (three l)⟩,fun l v => ?_,
    fun l v => ⟨small l v,cut4small (small l v)⟩,fun l => ⟨five l,cut5 (five l)⟩,fun l => ?_⟩
  · obtain ⟨v,e⟩ := four l v
    exact ⟨v,e,cut4 e.ge⟩
  · have deg : V 2 1=((4+4*d 1+d 2 : ℕ):ℝ) := by
      norm_num [V,mixedVolume,Finset.sum_range_succ,Nat.choose,unit]; ring
    have horizontal : 56≤V 2 1 := by rw [deg]; exact_mod_cast large l
    exact ⟨horizontal,fun η j hj => planeWindowHorizontalBudget d η j hj horizontal⟩

end
end SquareFreeQuintic
