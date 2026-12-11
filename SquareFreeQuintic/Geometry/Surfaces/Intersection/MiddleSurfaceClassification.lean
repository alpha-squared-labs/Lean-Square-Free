/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceIntermediateProjection
public import SquareFreeQuintic.Counting.Windows.Surfaces.MiddleWindowSurfaces
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceHodge
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticDualTrack
import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricModels

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The e ≥ 4 classification. The open geometric inputs are the
mixed inequality, Hodge index and the e=d=4 double-orbit
exclusion. The endpoint inequalities come from the actual branch. -/
theorem middleHighSurfaceAlternatives {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    {d : ℕ → ℕ} (full : fullProjections Z 2) (mixed : MixedDegrees Z 2 d) (high : 4≤d 0)
    (hodge : d 0*d 2 ≤ d 1^2)
    (mixedProjection : ∀ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3), sectionEquation Z I P l s →
      let k := Module.finrank (pairedField Z I) F
      2*(k*s)+k*l ≤ d 1)
    (quartic : d 0=4 → d 2=4 → (∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection Z I P 2 1) → 6≤d 1)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0<s → s≤3 → ∀ P, ¬birationalSection Z I P 1 s) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  have rows (I : Fin 3 ↪ Fin 5) : ∃ k l s : ℕ, 0<k ∧ 0<l ∧ 0<s ∧ 2*(k*l)≤d 2 ∧
      2*(k*s)+k*l≤d 1 ∧ (k*l=1 → 4 ≤ s) ∧
      (k=1 → l=2 → s=1 → ∃ P, birationalSection Z I P 2 1) := by
    obtain ⟨fin,l,s,P,hl,hs,eqn⟩ := pairedSectionExists Z (Or.inl rfl) full I
    let k := Module.finrank (pairedField Z I) F
    have hk : 0<k := Module.finrank_pos
    have rankOne (hk : k=1) : pairedField Z I = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hk
    refine ⟨k,l,s,Module.finrank_pos,hl,hs,(surfaceProjectionIntersectionBounds Z I full mixed eqn).2.1,
      mixedProjection I l s P eqn,?_,?_⟩
    · intro one; obtain ⟨hk,rfl⟩ := (mul_eq_one_iff_of_one_le hk hl).mp one
      by_contra! small
      exact noDirect I s hs (by omega) P ⟨eqn,rankOne hk⟩
    · rintro hk rfl rfl; exact ⟨P,eqn,rankOne hk⟩
  let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
  obtain ⟨k,l,s,hk,hl,hs,right,cross,large,_⟩ := rows I
  have uPos : 0<k*l := Nat.mul_pos hk hl
  by_cases small : d 2<4
  · have one : k*l=1 := by omega
    have four := large one
    have qs : s≤k*s := Nat.le_mul_of_pos_left s hk
    exact Or.inr (Or.inr (Or.inl ⟨high,by omega,by omega⟩))
  by_cases six : 6≤d 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨high,six,by omega⟩)))
  have both (ed : d 0=4 ∧ d 2=4) : False := by
    apply six (quartic ed.1 ed.2 ?_)
    intro J
    obtain ⟨k,l,s,hk,hl,hs,right,cross,large,found⟩ := rows J
    have up := Nat.mul_pos hk hl
    have qp := Nat.mul_pos hk hs
    have qs := Nat.le_mul_of_pos_left s hk
    have qk := Nat.le_mul_of_pos_right k hs
    have two : k*l=2 := by
      by_contra ne
      have one : k*l=1 := by omega
      have := large one; omega
    have rank : k=1 := by omega
    exact found rank (by simpa [rank] using two) (by omega)
  have twenty : 20 ≤ d 0*d 2 := by
    by_cases e : 5≤d 0
    · exact Nat.mul_le_mul e (show 4≤d 2 by omega)
    · have d5 : 5≤d 2 := by by_contra! bad; exact both ⟨by omega,by omega⟩
      exact Nat.mul_le_mul high d5
  have five : 5≤d 1 := by
    by_contra! bad
    have bound := Nat.pow_le_pow_left (show d 1 ≤ 4 by omega) 2
    omega
  by_cases e : 5≤d 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e,five,by omega⟩))))
  · have d5 : 5≤d 2 := by by_contra! bad; exact both ⟨by omega,by omega⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨high,five,d5⟩)))))


/-- The high-degree classification on the actual branch. -/
theorem middleHighSurfaceAlternativesOfProjection {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    {d : ℕ → ℕ} (full : fullProjections Z 2) (mixed : MixedDegrees Z 2 d) (high : 4 ≤ d 0)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0 < s → s ≤ 3 → ∀ P, ¬birationalSection Z I P 1 s) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) :=
  middleHighSurfaceAlternatives Z full mixed high (branchSurfaceHodgeIndex Z full.1 full.2.2.2 mixed)
    (fun I _ _ _ cut => surfaceProjectionMixedLower Z I full mixed cut)
    (quarticDualTrackMixedDegree Z full mixed) noDirect

/-- The actual quadric hypothesis gives three of the nine alternatives. -/
theorem middleQuadricSurfaceAlternatives {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    {d : ℕ → ℕ} (full : fullProjections Z 2) (mixed : MixedDegrees Z 2 d)
    (degree : projectedDegree Z.a 2 2) (bir : blockField Z.a = ⊤)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection Z I P 1 2) :
    middleSurfaceAlternatives (d 0) (d 1) (d 2) := by
  obtain ⟨e,types⟩ := quadricModels Z d full mixed degree bir excluded
  right; right; right; right; right; right
  exact types.imp (fun row => ⟨e,row⟩) (fun rows => rows.imp (fun row => ⟨e,row⟩) (fun row => ⟨e,row⟩))

/-- At the selected ray bounds with the branch's actual mixed degree
function, which can take arbitrary values above index two. -/
theorem middleSurfaceMixedThreshold (d : ℕ → ℕ) (types : middleSurfaceAlternatives (d 0) (d 1) (d 2))
    (i : Fin 9) (α : ℝ) (lo : (middleWindowRows i).lo ≤ α) (hi : α ≤ (middleWindowRows i).hi) :
    let row := middleWindowRows i
    ∃ t : ℝ, (t=row.tSurface ∨ t=1/4 ∨ t=1/3) ∧ ∀ j : ℝ, 0≤j →
      shortLatticeThreshold 2 d (leftWindowGridWeight α+j) (leftWindowGridWeight (5-2*α)+j) t+0.000001 ≤
        middleSurfaceExponent row.tSurface α+j := by
  have vol : mixedVolume 2 (middleModelDegree (d 0) (d 1) (d 2)) = mixedVolume 2 d := by
    funext a b; rw [middleModelVolume]; norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]
  simpa only [shortLatticeThreshold,vol] using middleWindowSurfaceChoice i α lo hi (d 0) (d 1) (d 2) types

end
end SquareFreeQuintic
