/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreComparison
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicCoordinateVertices
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import Mathlib.Tactic

/-! The five coordinate vertices in the quartic double orbit. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

private theorem countingCentreInjective (k : Fin 3) : Function.Injective (![0,1,k.natAdd 2] : Fin 3 → Fin 5) := by
  fin_cases k <;> decide

private def countingCentre (k : Fin 3) : Fin 3 ↪ Fin 5 :=
  ⟨![0,1,k.natAdd 2],countingCentreInjective k⟩

private theorem fourCoordinateComplement :
    ∀ (k l : Fin 3) (j : Fin 5), k ≠ l → j ≠ 0 → j ≠ 1 → j ≠ k.natAdd 2 → j ≠ l.natAdd 2 →
      ∀ i : Fin 5, i ≠ j → i = 0 ∨ i = 1 ∨ i = k.natAdd 2 ∨ i = l.natAdd 2 := by decide

/-- If both mixed endpoints are four and all ten triples are birational
of bidegree (2,1), all coordinate vertices lie on the actual left image. -/
theorem quarticLeftCoordinateVertices {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (left : e 0 = 4) (right : e 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) :
    ∀ j : Fin 5, fibreCentreOnProjectedSurface D.a (Pi.single j (1:ℂ)) := by
  classical
  have existsVertex : ∃ j : Fin 5, fibreCentreOnProjectedSurface D.a (Pi.single j (1:ℂ)) := by
    by_contra! none
    let J := fibreCentreSurfaceIdeal D.a
    have miss (I : Fin 3 ↪ Fin 5) :
        ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w := by
      obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
        (show ((univ : Finset (Fin 3)).map I).card < (univ : Finset (Fin 5)).card from by simp)
      refine ⟨Pi.single j 1,fun eq => ?_,fun i => Pi.single_eq_of_ne (fun eq => hj (mem_map.mpr ⟨i,mem_univ _,eq⟩)) _,none j⟩
      have atJ := congrFun eq j
      simp at atJ
    choose s U centre budget compare using fun k : Fin 3 =>
      quarticLeftCentreComparison D full mixed left right rows miss (countingCentre k)
    obtain ⟨_,T,top,nonneg,total⟩ := quarticLeftCoordinatePairDegree D full mixed left right rows miss 0 1 (by decide)
    let w (p : PrimeSpectrum A) := conePairLocalEuler J (X 0) (X 1) p
    have incl (k : Fin 3) : U k ⊆ T := by
      intro p hp
      obtain ⟨z,nz,on,axes,eq⟩ := centre k p hp
      refine (top p).mpr ⟨?_,eq ▸ (fibreCentrePointConeDegree z nz).1⟩
      rw [eq]
      refine sup_le ((fibreCentreConePointIdeal J (fibreCentreSurfaceHomogeneous D.a) z).mpr
        ((surfaceConePoints D.a z).mpr on)) (Ideal.span_le.mpr ?_)
      rintro _ (rfl|rfl)
      · change (X 0 : A) ∈ fibreCentreSurfaceIdeal z
        rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ 0),aeval_X]
        exact axes 0
      · change (X 1 : A) ∈ fibreCentreSurfaceIdeal z
        rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ 1),aeval_X]
        exact axes 1
    have disjoint : Set.PairwiseDisjoint (↑(univ : Finset (Fin 3)) : Set (Fin 3)) U := by
      intro k _ l _ kl
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨z,nz,on,axes,eq⟩ := centre k p hp
      obtain ⟨v,_,_,other,eq'⟩ := centre l p hq
      have mem : X (l.natAdd 2) ∈ p.asIdeal := by
        rw [eq',fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X]
        exact other 2
      have otherZero : z (l.natAdd 2) = 0 := by
        rwa [eq,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ _),aeval_X] at mem
      obtain ⟨j,live⟩ : ∃ j, z j ≠ 0 := by
        by_contra! vanish
        exact nz (funext vanish)
      have j₀ : j ≠ 0 := fun h => live (h.symm ▸ axes 0)
      have j₁ : j ≠ 1 := fun h => live (h.symm ▸ axes 1)
      have jk : j ≠ k.natAdd 2 := fun h => live (h.symm ▸ axes 2)
      have jl : j ≠ l.natAdd 2 := fun h => live (h.symm ▸ otherZero)
      have vanish (i : Fin 5) (hi : i ≠ j) : z i = 0 := by
        rcases fourCoordinateComplement k l j kl j₀ j₁ jk jl i hi with eq|eq|eq|eq
        · exact eq.symm ▸ axes 0
        · exact eq.symm ▸ axes 1
        · exact eq.symm ▸ axes 2
        · exact eq.symm ▸ otherZero
      have normalize : (z j)⁻¹ • z = Pi.single j (1:ℂ) := by
        funext i
        by_cases hi : i = j
        · simp [hi,Pi.smul_apply,smul_eq_mul,live]
        · simp [hi,Pi.smul_apply,smul_eq_mul,vanish i hi]
      have scaled := fibreCentreScaleConePoint J (fibreCentreSurfaceHomogeneous D.a)
        ((surfaceConePoints D.a z).mpr on) (z j)⁻¹
      rw [normalize] at scaled
      exact none j ((surfaceConePoints D.a _).mp scaled)
    have demand (k : Fin 3) : (3:ℤ) ≤ ∑ p ∈ U k, w p := by
      rw [←budget k]
      apply sum_le_sum
      intro p hp
      have zero : (2:Fin 3).succAbove (0:Fin 2) = 0 := by decide
      have one : (2:Fin 3).succAbove (1:Fin 2) = 1 := by decide
      simpa [zero,one,countingCentre,w,J] using compare k p hp 2
    let S := (univ : Finset (Fin 3)).biUnion U
    have lower : (∑ _ : Fin 3, (3:ℤ)) ≤ ∑ p ∈ S, w p := by
      rw [show S = univ.biUnion U from rfl,sum_biUnion disjoint]
      exact sum_le_sum fun k _ => demand k
    have upper : (∑ p ∈ S, w p) ≤ 4 := by
      rw [←total]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨k,_,hk⟩ := mem_biUnion.mp hp
        exact incl k hk
      · intro p hp _
        exact nonneg p hp
    norm_num at lower
    omega
  obtain ⟨j,on⟩ := existsVertex
  exact cubicCoordinateVertexOrbit D j on

end
end SquareFreeQuintic
