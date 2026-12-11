/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftProjection
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceHodge
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicDualTrack
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticDualTrack
import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneUnitBranch
import SquareFreeQuintic.Geometry.Branches.BranchFieldEquiv
import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceIntermediateProjection
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Tactic

/-! Horizontal degree of surfaces with birational paired sections of bidegree `(2,1)`. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter
noncomputable section

private theorem surfaceHorizontalDegreeBoundOfBirationalTwoOneSmall {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ) (h : fullProjections D 2)
    (hm : MixedDegrees D 2 d)
    (horbits : ∀ ι : Fin 3 ↪ Fin 5, ∃ P, birationalSection D ι P 2 1) :
    41 ≤ 4*d 0 + 4*d 1 + d 2 := by
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨P,cut⟩ := horbits I
  have rank := IntermediateField.finrank_eq_one_iff_eq_top.mpr cut.2
  obtain ⟨left,right,_⟩ := surfaceProjectionIntersectionBounds D I h hm cut.1
  have cross := surfaceProjectionMixedLower D I h hm cut.1
  simp only [rank,one_mul] at left right cross
  have rightFour : 4 ≤ d 2 := right
  have mixedFour : 4 ≤ d 1 := cross
  have unitRows (J : Fin 3 ↪ Fin 5) : ∃ (l s : ℕ) (Q : BiPoly 3),
      sectionEquation D J Q l s ∧ Module.finrank (pairedField D J) K*s=1 := by
    obtain ⟨Q,row⟩ := horbits J
    exact ⟨2,1,Q,row.1,by rw [mul_one]; exact IntermediateField.finrank_eq_one_iff_eq_top.mpr row.2⟩
  by_cases one : d 0=1
  · obtain ⟨m⟩ := planeUnitBranchModel D h hm one
    obtain ⟨Q,row⟩ := horbits m.idx
    have eq := tendsto_nhds_unique
      (pairedHilbert D 2 m.l 1 (Or.inl rfl) m.idx m.P m.sectionEq.1 1 1 one_pos one_pos)
      (pairedHilbert D 2 2 1 (Or.inl rfl) m.idx Q row.1 1 1 one_pos one_pos)
    norm_num [pairedVolume] at eq
    have l : m.l=2 := by exact_mod_cast (show (m.l:ℝ)=2 by linarith)
    have bound := (planeUnitBranchDegrees D h m).2.2.2.2.2
    omega
  by_cases two : d 0=2
  · obtain ⟨l,s,Q,row,q⟩ := unitRows I
    have bir := (cubicSpanTripleField D h I row q).2
    have degree : projectedDegree D.a 2 2 := two ▸ cubicSpanBirationalDegree D h hm bir
    exact (quadricLeftNotAllUnit D h degree unitRows).elim
  by_cases three : d 0=3
  · obtain ⟨mixedEight,_⟩ := cubicSpanWindowDualTrack D h hm three (fun J => by
      obtain ⟨Q,row⟩ := horbits J
      exact ⟨Q,row.1,IntermediateField.finrank_eq_one_iff_eq_top.mpr row.2⟩)
    omega
  have hodge := branchSurfaceHodgeIndex D h.1 h.2.2.2 hm
  have fromTwenty (twenty : 20 ≤ d 0*d 2) : 5 ≤ d 1 := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (show d 1≤4 by omega) 2
    omega
  by_cases four : d 0=4
  · by_cases j : d 2=4
    · have six := quarticDualTrackMixedDegree D h hm four j horbits
      omega
    · have jFive : 5 ≤ d 2 := by omega
      have five := fromTwenty (Nat.mul_le_mul four.ge jFive)
      omega
  · have eFive : 5 ≤ d 0 := by omega
    have five := fromTwenty (Nat.mul_le_mul eFive rightFour)
    omega

/-- For a full surface projection with birational sections of bidegree `(2,1)` on all
retained triples, the horizontal degree `4*d 0 + 4*d 1 + d 2` is at least `41`. -/
theorem surfaceHorizontalDegreeBoundOfBirationalTwoOne {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (d : ℕ → ℕ) (h : fullProjections D 2) (hm : MixedDegrees D 2 d)
    (horbits : ∀ ι : Fin 3 ↪ Fin 5, ∃ P, birationalSection D ι P 2 1) :
    41 ≤ 4*d 0 + 4*d 1 + d 2 := by
  let _ : Small.{0} K := branchFieldSmall D
  let e : K ≃ₐ[ℂ] Shrink.{0} K := (Shrink.algEquiv ℂ K).symm
  exact surfaceHorizontalDegreeBoundOfBirationalTwoOneSmall (branchOfFieldEquiv D e) d (branchFieldEquivFull D e h)
    (branchFieldEquivMixed D e hm) fun I => by
      obtain ⟨P,row⟩ := horbits I
      exact ⟨P,branchFieldEquivBirational D e I row⟩

end
end SquareFreeQuintic
