/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencil
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanPlane
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicThreeSpaceEquation
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCentres
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicNonvertex
import Mathlib.Tactic

/-! The actual paired degree in the plane double-cover case. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset Module MvPolynomial Submodule OAI.QuarticPowerFree
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- A left image of projective degree one has a three-dimensional span.
Every retained triple spans its same linear system. -/
theorem planeDoubleCoverLeftSpan (D : Branch K) (full : fullProjections D 2)
    (plane : projectedDegree D.a 2 1) :
    finrank ℂ (span ℂ (Set.range D.a)) = 3 ∧
      ∀ I : Fin 3 ↪ Fin 5, span ℂ (Set.range (D.a ∘ I)) = span ℂ (Set.range D.a) := by
  classical
  let rank := finrank ℂ (span ℂ (Set.range D.a))
  have rI (I : Fin 3 ↪ Fin 5) : finrank ℂ (span ℂ (Set.range (D.a ∘ I))) = 3 := by
    have dimension := cubicSpanTripleHilbert D full I 1
    rw [pow_one] at dimension
    exact dimension
  have inc (I : Fin 3 ↪ Fin 5) : span ℂ (Set.range (D.a ∘ I)) ≤ span ℂ (Set.range D.a) :=
    span_mono (Set.range_comp_subset_range ..)
  let _ : Module.Finite ℂ (span ℂ (Set.range D.a)) := Module.Finite.of_fg (fg_span (Set.finite_range D.a))
  have low : 3 ≤ rank := (rI (Fin.castLEEmb (by decide))).symm.le.trans (finrank_mono (inc _))
  have high : rank ≤ 5 := by
    simpa only [rank,Set.finrank,Fintype.card_fin] using finrank_range_le_card (R := ℂ) D.a
  have notFive : rank ≠ 5 := by
    intro h
    have independent : LinearIndependent ℂ D.a :=
      linearIndependent_iff_card_le_finrank_span.mpr (by simp only [Fintype.card_fin]; exact h.ge)
    have dim := (fibreCentreProjectedConeDegree D.a D.normalized.1 1 one_pos plane).1
    obtain ⟨G,out,centres⟩ := surfaceNonvertexOpen D.a D.normalized.1 independent dim
    obtain ⟨p,on,live⟩ := livePoint (fibreCentreSurfaceIdeal D.a) out
    obtain ⟨hp,nonvertex⟩ := centres p on live
    obtain ⟨_,n,_,_,_,positive,strict,_⟩ :=
      surfaceInnerHomogeneousEquation D.a D.normalized.1 one_pos plane p on hp nonvertex
    omega
  have notFour : rank ≠ 4 := by
    intro eq
    let I : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)
    let a := D.a ∘ I
    have independent : LinearIndependent ℂ a := fourIndependent D full eq I
    obtain ⟨F,hom,irreducible,ker⟩ := surfaceThreeSpaceEquation D full one_pos plane eq I
    have zero := (ker F).mpr dvd_rfl
    rw [fibreCentreRayHomogeneous a F 1 hom,pow_one,mul_eq_zero] at zero
    have vanished : aeval a F = 0 :=
      Polynomial.C_eq_zero.mp (zero.resolve_right Polynomial.X_ne_zero)
    have mem : F ∈ span ℂ (Set.range (X : Fin 4 → MvPolynomial (Fin 4) ℂ)) := by
      rw [←homogeneousSubmodule_one_eq_span_X]
      exact hom
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp mem
    have eqn : ∑ i, c i • a i = 0 := by
      simpa only [map_sum,map_smul,aeval_X,vanished] using congrArg (aeval a) hc
    have each := Fintype.linearIndependent_iff.mp independent c eqn
    exact irreducible.ne_zero (hc.symm.trans (by simp [each]))
  have eq : rank = 3 := by omega
  exact ⟨eq,fun I => Submodule.eq_of_le_of_finrank_le (inc I) (eq.trans (rI I).symm).le⟩

private theorem planeRightLinearGenerates (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l 1) :
    blockField D.a = ⊤ := by
  let E := blockField D.a
  let x := D.a ∘ I
  let N := planeSectionWeight P (D.θ ∘ I)
  let L := planeSectionWeight P (fun _ => 1)
  have am (i : Fin 5) : D.a i ∈ E := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  let u (i : Fin 3) : E := ⟨D.a (I i),am (I i)⟩
  have ev (H : MvPolynomial (Fin 3) ℂ) : aeval x H ∈ E := by
    have eq := comp_aeval_apply u E.val H
    change (aeval u H : E).val = aeval x H at eq
    exact eq ▸ (aeval u H).property
  obtain ⟨_,_,live,value⟩ := planeBranchRawPencil D full I row
  have ne : aeval x L ≠ 0 := live
  have time : D.n ∈ E := by
    have eq : D.n = aeval x N / aeval x L := (eq_div_iff ne).mpr value.symm
    exact eq ▸ E.div_mem (ev N) (ev L)
  let q (i : Fin 5) := D.n-algebraMap ℂ K (D.θ i)
  have qm (i : Fin 5) : q i ∈ E := E.sub_mem time (E.algebraMap_mem _)
  have qn : q 0 ≠ 0 := fun h => full.2.2.2 ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap _)
  have bm (i : Fin 5) : D.b i ∈ E := by
    have eq : D.b i = q i/(q 0*D.a i^2) :=
      (eq_div_iff (mul_ne_zero qn (pow_ne_zero _ (D.unitCoords i).1))).mpr (by
        rw [mul_comm]
        exact D.incidence i)
    exact eq ▸ E.div_mem (qm i) (E.mul_mem (qm 0) (E.toSubalgebra.pow_mem (am i) 2))
  apply top_unique
  rw [←D.generated]
  exact IntermediateField.adjoin_le_iff.mpr (by rintro _ (⟨i,rfl⟩|⟨i,rfl⟩); exacts [am i,bm i])

/-- On a surface of left degree two with planar left image, every
positive-bidegree paired equation has right degree two and the paired
projection is birational. This uses the actual function-field degrees. -/
theorem planeDoubleCoverProjection (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (e : d 0=2) (plane : projectedDegree D.a 2 1)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hs : 0<s) (row : sectionEquation D I P l s) :
    s = 2 ∧ pairedField D I = ⊤ := by
  obtain ⟨δ,degree,eq⟩ := surfaceLeftCompleteDegree D full mixed
  have δeq : δ = 1 := by exact_mod_cast (tendsto_nhds_unique degree.2 plane.2)
  have rank : finrank (blockField D.a) K = 2 := by simpa only [e,δeq,mul_one] using eq.symm
  have notOne : s ≠ 1 := by
    intro one
    have bir := planeRightLinearGenerates D full I (one ▸ row)
    exact (by decide : (1:ℕ) ≠ 2) ((IntermediateField.finrank_eq_one_iff_eq_top.mpr bir).symm.trans rank)
  let _ : FiniteDimensional (pairedField D I) K := pairedProjectionFinite D 2 I full.1 full.2.1
  let k := finrank (pairedField D I) K
  have live : 0<k := Module.finrank_pos
  have upper : k*s ≤ 2 := e ▸ (surfaceProjectionIntersectionBounds D I full mixed row).1
  have slo : s ≤ k*s := by simpa using Nat.mul_le_mul_right s live
  have two : s = 2 := by omega
  have one : k = 1 := by rw [two] at upper; omega
  exact ⟨two,IntermediateField.finrank_eq_one_iff_eq_top.mp one⟩

end
end SquareFreeQuintic
