/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricNoCentreModel
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseRightDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentRightDegree
import SquareFreeQuintic.Geometry.Branches.BranchFieldEquiv
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Tactic

/-! The three coordinatewise lower bounds for the birational quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset
noncomputable section

set_option maxHeartbeats 1250000 in
private theorem quadricModelsInComplexUniverse {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (d : ℕ → ℕ) (full : fullProjections D 2) (mixed : MixedDegrees D 2 d)
    (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2) :
    2 ≤ d 0 ∧ ((10 ≤ d 1 ∧ 4 ≤ d 2) ∨ (9 ≤ d 1 ∧ 12 ≤ d 2) ∨ (8 ≤ d 1 ∧ 20 ≤ d 2)) := by
  classical
  obtain ⟨left,right,fixed⟩ := quadricFixedModelOrZero D full degree bir mixed excluded
  refine ⟨left.ge,?_⟩
  by_cases large : 10 ≤ d 1
  · exact Or.inl ⟨large,right⟩
  obtain ⟨bad,finite,zero⟩ := fixed.resolve_left large
  obtain ⟨z,hz⟩ := finite.exists_notMem
  obtain ⟨_,c,live,relation⟩ := quadricLeftSpan D full degree
  have occupied : ∃ p q : Fin 5, p ≠ q ∧ fibreCentreOnProjectedSurface D.a (quadricLeftCentre c p q) := by
    by_contra miss
    have bound := quadricZeroFixedNoCentreModel D full degree bir mixed left c live relation
      (fun p q apart on => miss ⟨p,q,apart,on⟩) z (zero z hz)
    omega
  obtain ⟨ρ,adjacent,orbit⟩ := quadricLeftCyclicCentreNumbering D full degree c live relation occupied
  let frame := quadricTangentCoordinateFrame ρ
  obtain ⟨F,hom,irr,kernel⟩ := quadricLeftEquation D full degree (cubicCommonPlaneCoordinates frame)
  obtain ⟨Q,form⟩ := homogeneousQuadricForm F hom
  have onQuadric (v : Fin 5 → ℂ) (rel : ∑ k,c k*v k=0) :
      fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates frame)=0 := by
    rw [form]
    exact surfaceThreeSpaceChartEquation D frame c (live _) relation F hom kernel v (by simpa using rel)
  rcases quadricDiagonalCentreOrdersUniform D full degree c live relation ρ frame adjacent Q onQuadric with
    tangent | transverse
  · obtain ⟨E,p,s,N,L,k,_,ind,sn,Ln,prim,time,actual,square,axis,_,lower,upper,coordinates⟩ :=
      quadricZeroFixedTangentTimeBounds D full degree bir mixed z (zero z hz)
        ρ c live relation adjacent orbit F hom irr kernel Q form tangent
    rw [left] at upper
    have degreeSix : k=6 := by omega
    let pencil : QuadricTangentSmallPencil D c (d 1) :=
      ⟨ρ,E,p,s,N,L,k,ind,sn,Ln,prim,time,actual,square,axis,degreeSix,upper,coordinates⟩
    have mixedEq := quadricTangentSmallPencilMixedDegree pencil live full mixed left
    have allCentres (i : Fin 5) : fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ (i+1))) :=
      (adjacent i (i+1) ((by decide : ∀ j : Fin 5, j ≠ j+1) i)).mpr (Or.inl rfl)
    have rightBound := quadricTangentSmallPencilRightDegree pencil live full mixed relation allCentres orbit
    exact Or.inr (Or.inr ⟨mixedEq.ge,rightBound⟩)
  · exact Or.inr (Or.inl (quadricZeroFixedTransverseModel D full degree bir mixed left
      z (zero z hz) frame ρ c live relation F hom irr kernel Q form adjacent transverse))

/-- Coordinatewise lower bounds for the three exceptional quadric models. -/
theorem quadricModels {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (d : ℕ → ℕ) (full : fullProjections D 2) (mixed : MixedDegrees D 2 d)
    (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2) :
    2 ≤ d 0 ∧ ((10 ≤ d 1 ∧ 4 ≤ d 2) ∨ (9 ≤ d 1 ∧ 12 ≤ d 2) ∨ (8 ≤ d 1 ∧ 20 ≤ d 2)) := by
  let _ : Small.{0} K := branchFieldSmall D
  let e : K ≃ₐ[ℂ] Shrink.{0} K := (Shrink.algEquiv ℂ K).symm
  let Z := branchOfFieldEquiv D e
  have zfull := branchFieldEquivFull D e full
  have zdegree : projectedDegree Z.a 2 2 := by
    refine ⟨zfull.2.1,degree.2.congr fun n => ?_⟩
    rw [biHilbertScaledImage e.toAlgHom e.injective D.a (fun _ => 1) Z.a (fun _ => 1) 1 1
      one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => by simp) n 0]
  have zbir : blockField Z.a = ⊤ := by
    change IntermediateField.adjoin ℂ (Set.range (e ∘ D.a)) = ⊤
    rw [Set.range_comp]
    change IntermediateField.adjoin ℂ (e.toAlgHom '' Set.range D.a) = ⊤
    rw [←IntermediateField.adjoin_map ℂ _ e.toAlgHom,
      show IntermediateField.adjoin ℂ (Set.range D.a) = ⊤ from bir,
      IntermediateField.map_top,e.fieldRange_eq_top]
  have zexcluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection Z I P 1 2 := by
    rintro ⟨I,P,row⟩
    have back : branchOfFieldEquiv Z e.symm = D := by
      cases D
      simp [Z,branchOfFieldEquiv,Function.comp_def]
    have transported := branchFieldEquivBirational Z e.symm I row
    rw [back] at transported
    exact excluded ⟨I,P,transported⟩
  exact quadricModelsInComplexUniverse Z d zfull (branchFieldEquivMixed D e mixed) zdegree zbir zexcluded

end
end SquareFreeQuintic
