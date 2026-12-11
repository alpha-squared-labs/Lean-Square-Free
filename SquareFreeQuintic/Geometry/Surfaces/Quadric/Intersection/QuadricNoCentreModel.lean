/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffinePairLength
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeMemberColumns
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import Mathlib.Tactic

/-! The centre-free case of the zero-fixed-part quadric pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

set_option maxHeartbeats 2400000 in
/-- With zero fixed contribution and no occupied projection centre, the
left degree of the moving time section is at least sixteen. -/
theorem quadricZeroFixedNoCentreModel {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (endpoint : d 0 = 2)
    (c : V) (live : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (noCentre : ∀ i j, i ≠ j → ¬fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j))
    (z₀ : ℂ) (zero : ∀ i, branchTimeCoordinateLeft D z₀ i = 0) :
    16 ≤ 4+d 1 := by
  let e := Equiv.refl (Fin 5)
  obtain ⟨F,hom,irr,kernel⟩ := quadricLeftEquation D full degree (cubicCommonPlaneCoordinates e)
  obtain ⟨Q,form⟩ := homogeneousQuadricForm F hom
  obtain ⟨h,E,model⟩ := quadricIntegralChartForm F irr Q form
  obtain ⟨E',model',inside⟩ := quadricChartAvoidCoordinatePairs D full degree e c (live _) relation
    F hom irr kernel Q form h E model
  have modelEq (w : Fin 4 → ℂ) : quadricChartForm h (E' w) = aeval w F := (model' w).trans (form w)
  obtain ⟨p,s,N,L,ind,_,snz,_,prim,ratio,value,_,cop,root⟩ :=
    quadricZeroFixedPencilOnChart D full degree bir mixed z₀ zero h e c live relation F hom irr kernel Q form E' model'
  let a := quadricChartCoordinate h e c E'
  have one : (1:A) ∈ Submodule.span ℂ (Set.range a) := quadricChartCoordinateSpan h e c E' 3
  have axes (k : Fin 2) : (X k : A) ∈ Submodule.span ℂ (Set.range a) := by
    fin_cases k
    · exact quadricChartCoordinateSpan h e c E' 1
    · exact quadricChartCoordinateSpan h e c E' 2
  let i : Fin 5 := 0
  have length (j : Fin 5) (apart : i ≠ j) :
      2 ≤ Module.finrank ℂ (A ⧸ Ideal.span {a i,a j}) :=
    quadricChartPairAffineLength D full degree h e c E' p ind s snz value i j apart (inside i j apart)
  obtain ⟨z,hz⟩ := (Set.finite_range D.θ).exists_notMem
  have nz (k : Fin 5) : z ≠ D.θ k := fun eq => hz ⟨k,eq.symm⟩
  obtain ⟨v,vind⟩ := quadricRestrictedTimeMemberColumns D.θ D.distinct a N L root i z
    (cop i) (fun j k ij ik jk x hi hj => quadricChartNoTripleZero D h e c live relation F hom kernel
      E' modelEq noCentre i j k ij ik jk x hi hj) length
  have bound := quadricAffineTimeMemberColumnsDegree D full mixed p ind s a value N L prim ratio root
    one axes z nz i 16 v vind
  simpa only [endpoint,one_mul,show 2*2=4 by decide] using bound

end
end SquareFreeQuintic
