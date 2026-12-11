/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Vertices.QuarticVertexLayers
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicRetainedHilbert
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import Mathlib.Tactic

/-! The mixed-degree obstruction to a varying right residue over a quartic vertex. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter
open scoped Topology

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Two omitted vertices contribute extra columns on the same positive
Hilbert ray. At the quartic endpoints, the ray `(1,2)` already forces
`HJ ≥ 6` if a right residue varies over any vertex. -/
theorem quarticMixedDegreeOfVaryingVertex (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (left : d 0 = 4) (right : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (v : Fin 5) (Q : VertexRightValuation D.a D.b v) :
    6 ≤ d 1 := by
  classical
  let V (i : Fin 5) := Classical.choice (quarticVertexValuationOrbit D v Q i)
  choose t ne least using fun i => vertexValuationLeftMinimum D.a (fun j => (D.unitCoords j).1) i (V i).ring
  obtain ⟨p,q,diff,tp,tq⟩ := vertexValuationOmittedPair t
  let S := (univ.erase p).erase q
  have card : S.card = 3 := by
    simp [S,card_erase_of_mem (mem_erase.mpr ⟨diff.symm,mem_univ q⟩)]
  obtain ⟨I,range⟩ := enumerateAxes S card
  have same : univ.image I = S := by
    ext i
    simpa [Finset.mem_image] using range i
  let e : Fin 2 ↪ Fin 5 := ⟨![p,q],by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have omitted (i : Fin 2) : e i ∉ S := by
    fin_cases i
    · change p ∉ S
      simp [S]
    · change q ∉ S
      simp [S]
  have kept (i : Fin 2) : t (e i) ∈ S := by
    fin_cases i
    · exact mem_erase.mpr ⟨tp,mem_erase.mpr ⟨ne p,mem_univ _⟩⟩
    · exact mem_erase.mpr ⟨ne q,mem_erase.mpr ⟨tq,mem_univ _⟩⟩
  have augmented (m n : ℕ) :
      biHilbert (cubicRetainedLeft D.a S) D.b m n + 2*(m*(n+1)) ≤ biHilbert D.a D.b m n := by
    simpa only [Fintype.card_fin] using quarticVertexHilbertAugmentation D.a D.b
      (fun j => (D.unitCoords j).1) (fun j => (D.unitCoords j).2) S e omitted
      (t ∘ e) kept (fun i => V (e i)) (fun i j hj => least (e i) j hj) m n
  have field := (doubleOrbitLeftProjection D full mixed rows).1 I
  obtain ⟨_,_,retained⟩ := cubicRetainedHilbertCompare D I full field
  rw [same] at retained
  obtain ⟨P,eqn,_⟩ := rows I
  have pairRay := pairedHilbert D 2 2 1 (Or.inl rfl) I P eqn 1 2 one_pos (by decide)
  have fullRay := mixed 1 2 one_pos (by decide)
  have extraRay : Tendsto (fun k : ℕ => (4*(k*(2*k+1)) : ℝ)/(k:ℝ)^2) atTop (𝓝 8) := by
    apply (quadraticLimit 8 4 0).congr
    intro k
    ring
  have comparison : pairedVolume 2 2 1 (↑(1:ℕ)) (↑(2:ℕ)) + 8 ≤
      mixedVolume 2 d (↑(1:ℕ)) (↑(2:ℕ)) := by
    apply le_of_tendsto_of_tendsto (pairRay.add extraRay) fullRay
    filter_upwards with k
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have bound := (Nat.add_le_add_right (retained k (2*k)).2.2 _).trans (augmented k (2*k))
    have realBound : (biHilbert (D.a ∘ I) (D.b ∘ I) k (2*k) : ℝ) +
        2*((k:ℝ)*(2*k+1)) ≤ biHilbert D.a D.b k (2*k) := by exact_mod_cast bound
    simp only [show (2:ℕ).factorial = 2 by decide, Nat.cast_ofNat, mul_one, one_mul,
      Nat.mul_comm k 2]
    linarith only [realBound]
  norm_num [pairedVolume,mixedVolume,sum_range_succ,Nat.choose,left,right] at comparison
  by_contra! small
  have le : (d 1 : ℝ) ≤ 5 := by exact_mod_cast (show d 1 ≤ 5 by omega)
  linarith only [comparison,le]

end SquareFreeQuintic
