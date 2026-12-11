/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicThreeSpaceEquation
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCentres
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicNonvertex
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicQuadrics
import Mathlib.Tactic

/-! The actual degree-two left image and the first bounds. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Module Filter
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The degree-two left image spans a three-space. Its
linear equation has all five coefficients nonzero. -/
theorem quadricLeftSpan (D : Branch K) (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) :
    finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4 ∧
      ∃ c : Fin 5 → ℂ, (∀ i,c i ≠ 0) ∧ ∑ i,c i • D.a i = 0 := by
  have lower := surfaceSpanAtLeastFour D full degree (by decide : (2:ℕ) ≠ 1)
  have upper : ¬5 ≤ finrank ℂ (Submodule.span ℂ (Set.range D.a)) := by
    intro large
    have ind : LinearIndependent ℂ D.a := by
      apply linearIndependent_iff_card_le_finrank_span.mpr
      change 5 ≤ finrank ℂ (Submodule.span ℂ (Set.range D.a))
      exact large
    have dim := (fibreCentreProjectedConeDegree D.a D.normalized.1 2 (by decide) degree).1
    obtain ⟨G,out,centres⟩ := surfaceNonvertexOpen D.a D.normalized.1 ind dim
    obtain ⟨o,on,live⟩ := livePoint (fibreCentreSurfaceIdeal D.a) out
    obtain ⟨oi,notVertex⟩ := centres o on live
    obtain ⟨Q,n,nz,hom,val,pos,small,_⟩ :=
      surfaceInnerHomogeneousEquation D.a D.normalized.1 (by decide) degree o on oi notVertex
    have one : n=1 := by omega
    let L : homogeneousSubmodule (Fin 5) ℂ 1 := ⟨Q,one ▸ hom⟩
    have zero : L = 0 := (minimalCubicLinearForms D.a ind).1 (by
      change aeval D.a Q = aeval (R := ℂ) D.a 0
      simpa using val)
    exact nz (congrArg Subtype.val zero)
  have rank : finrank ℂ (Submodule.span ℂ (Set.range D.a)) = 4 := by omega
  exact ⟨rank,linearRelation D full rank⟩

/-- Any four retained original left coordinates give the irreducible
quadratic equation of the degree-two image. -/
theorem quadricLeftEquation (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (U : Fin 4 ↪ Fin 5) :
    ∃ F : MvPolynomial (Fin 4) ℂ, F.IsHomogeneous 2 ∧ Irreducible F ∧
      ∀ Q, fibreCentreRayMap (D.a ∘ U) Q = 0 ↔ F ∣ Q :=
  surfaceThreeSpaceEquation D full (by decide) degree (quadricLeftSpan D full degree).1 U

/-- A quadric left image has a retained triple of degree greater than one.
This uses the projection constraint in the actual spanning three-space. -/
theorem quadricLeftNotAllUnit (D : Branch K) (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) :
    ¬ (∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s = 1) := by
  intro unit
  exact cubicSpanNotThreeSpace D full (fun I _ => unit I) (quadricLeftSpan D full degree).1

/-- A birational quadric left image has a retained
triple of left projection degree two. -/
theorem quadricLeftProjectionDegreeTwo (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (degree : projectedDegree D.a 2 2)
    (bir : blockField D.a = ⊤) :
    d 0 = 2 ∧ ∃ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3), 0 < l ∧ 0 < s ∧
      sectionEquation D I P l s ∧ finrank (pairedField D I) K * s = 2 := by
  have e : d 0 = 2 := by
    have h := tendsto_nhds_unique (cubicSpanBirationalDegree D full mixed bir).2 degree.2
    exact_mod_cast h
  refine ⟨e,?_⟩
  by_contra none
  apply quadricLeftNotAllUnit D full degree
  intro I
  obtain ⟨fin,l,s,P,hl,hs,cut⟩ := pairedSectionExists D (Or.inl rfl) full I
  let _ := fin
  have pos := Nat.mul_pos (Module.finrank_pos (R := pairedField D I) (M := K)) hs
  have le := (surfaceProjectionIntersectionBounds D I full mixed cut).1.trans_eq e
  have ne : finrank (pairedField D I) K * s ≠ 2 := fun h => none ⟨I,l,s,P,hl,hs,cut,h⟩
  exact ⟨l,s,P,cut,by omega⟩

/-- The initial right and mixed intersection bounds
after excluding a birational (1,2) section. -/
theorem quadricLeftBaseBounds (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (degree : projectedDegree D.a 2 2)
    (bir : blockField D.a = ⊤)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2) :
    d 0 = 2 ∧ 6 ≤ d 1 ∧ 4 ≤ d 2 := by
  obtain ⟨e,I,l,s,P,hl,hs,cut,q⟩ := quadricLeftProjectionDegreeTwo D full mixed degree bir
  let _ := pairedProjectionFinite D 2 I full.1 full.2.1
  let k := finrank (pairedField D I) K
  have kPos : 0 < k := Module.finrank_pos
  have u : 2 ≤ k*l := by
    by_contra! small
    have one : k*l = 1 := by have := Nat.mul_pos kPos hl; omega
    obtain ⟨ko,lo⟩ := (mul_eq_one_iff_of_one_le kPos hl).mp one
    have two : s=2 := by simpa [ko] using (show k*s=2 from q)
    have row : birationalSection D I P 1 2 :=
      ⟨by simpa only [lo,two] using cut,IntermediateField.finrank_eq_one_iff_eq_top.mp ko⟩
    exact excluded ⟨I,P,row⟩
  obtain ⟨_,right,cross⟩ := surfaceProjectionIntersectionBounds D I full mixed cut
  have mixedLo := cross (Or.inl (q.trans e.symm))
  change 2*(k*l) ≤ d 2 at right
  change 2*(k*s)+k*l ≤ d 1 at mixedLo
  change k*s = 2 at q
  exact ⟨e,by omega,by omega⟩

end
end SquareFreeQuintic
