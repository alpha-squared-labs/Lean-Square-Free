/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Interpolation.RightLinearInterpolation
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowLimits
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneUnitBranch

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

/-- Moving right-linear equations obey in the zero time layer.
The next time layer has pure spatial degree at most λ−2. -/
theorem rightLinearSliceLimitOrder {r : ℕ} (l : ℕ) (roots : Fin (r+1) → ℂ)
    (H w ξ : ℝ) (one : 1≤H) (hw : 0≤w) (W : Set (BiPoly (r+1) × ℂ × (Fin r → ℂ)))
    (data : ∀ q∈W, bidegree q.1 l 1 ∧ q.1≠0 ∧ ‖q.2.1‖≤H ∧ ∀ j, 1/H≤‖q.2.2 j‖ ∧ ‖q.2.2 j‖≤H) :
    ∀ v∈pairedRelationLimits (windowClearedEquation l 1 roots) (realizedWindowParameters l 1 W),
      ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin r => w)) m ≤
        max ((rightLinearSliceDegree l:ℝ)*w) (1-ξ+((l-2:ℕ):ℝ)*w) ∧ v m≠0 := by
  let S : Set (BiPoly (r+1)) := {P | bidegree P l 1}
  refine rightLinearWindowLimitOrderOfContact S ?_ roots H w ξ one hw W ?_
  · intro P fits z c A _ lim
    exact movingWindowInterpolation (rightLinearSliceInterpolation (r+1) l) P fits z c A lim
  · intro q hq
    obtain ⟨deg,nz,scale,center⟩ := data q hq
    exact ⟨⟨deg,deg,nz⟩,scale,center⟩

/-- Parameters of the three rows using a right-linear projected relation. -/
def planeProjectedRow (l : ℕ) (w z D : ℝ) : Prop :=
  (l=3 ∧ z=5*w ∧ D=6*w) ∨ (l=4 ∧ z=6*w ∧ D=8*w) ∨ (l=5 ∧ z=1 ∧ D=max (9*w) (1+3*w))

/-- For each of the other three fixed plane models, every normalized
limit has a coefficient at or below its prescribed weight. -/
theorem planeProjectedWindowWeights (l : ℕ) (w z D : ℝ) (hw : 0≤w)
    (row : planeProjectedRow l w z D)
    (roots : Fin 3 → ℂ) (H : ℝ) (one : 1≤H) (W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)))
    (data : ∀ q∈W, bidegree q.1 l 1 ∧ q.1≠0 ∧ ‖q.2.1‖≤H ∧ ∀ j, 1/H≤‖q.2.2 j‖ ∧ ‖q.2.2 j‖≤H) :
    ∀ v∈pairedRelationLimits (windowClearedEquation l 1 roots) (realizedWindowParameters l 1 W),
      ∃ m, Finsupp.weight (Option.elim' z (fun _ : Fin 2 => w)) m ≤ D ∧ v m≠0 := by
  have bound := rightLinearSliceLimitOrder l roots H w (1-z) one hw W data
  rw [show 1-(1-z)=z by ring] at bound
  have cap : max ((rightLinearSliceDegree l:ℝ)*w) (z+((l-2:ℕ):ℝ)*w)≤D := by
    rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [rightLinearSliceDegree] <;> linarith
  intro v hv
  obtain ⟨m,low,live⟩ := bound v hv
  exact ⟨m,low.trans cap,live⟩

/-- On the actual plane chart the selected (λ,1) equation of the branch,
with any bounded admissible scale and center, belongs to the same family
for which all normalized limits satisfy the fixed-row weight bound. -/
theorem planeBranchProjectedWindowWeights {K : Type*} [Field K] [Algebra ℂ K] (Z : Branch K)
    (p : PlaneBranchPencilModel Z) (w z D : ℝ) (hw : 0≤w)
    (row : planeProjectedRow p.l w z D)
    (H : ℝ) (one : 1≤H) :
    ∃ W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)),
      (∀ s : ℂ, ‖s‖≤H → ∀ x : Fin 2 → ℂ, (∀ j, 1/H≤‖x j‖ ∧ ‖x j‖≤H) → (p.P,s,x)∈W) ∧
      ∀ v∈pairedRelationLimits (windowClearedEquation p.l 1 (Z.θ ∘ p.idx)) (realizedWindowParameters p.l 1 W),
        ∃ m, Finsupp.weight (Option.elim' z (fun _ : Fin 2 => w)) m ≤ D ∧ v m≠0 := by
  let W : Set (BiPoly 3 × ℂ × (Fin 2 → ℂ)) :=
    {q | bidegree q.1 p.l 1 ∧ q.1≠0 ∧ ‖q.2.1‖≤H ∧ ∀ j, 1/H≤‖q.2.2 j‖ ∧ ‖q.2.2 j‖≤H}
  refine ⟨W,fun s hs x hx => ⟨p.sectionEq.1.1,?_,hs,hx⟩,
    planeProjectedWindowWeights p.l w z D hw row _ H one W (fun _ mem => mem)⟩
  intro zero
  change p.P=0 at zero
  exact p.sectionEq.1.2.1 (zero ▸ Ideal.zero_mem _)

end
end SquareFreeQuintic
