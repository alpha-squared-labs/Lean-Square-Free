/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreSectionSupport
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftBaseLocus
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
import all SquareFreeQuintic.Geometry.Projections.PairedLeftProjectionRank
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanThreeSpaceObstruction
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicBranchLines
import Mathlib.Tactic

/-! Birationality and proper centre lines on the cubic image. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset MvPolynomial Submodule Module
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- On a surface with `H² = 3`, a single retained left triple of degree
at most two implies that the complete left projection is birational. -/
theorem cubicLeftProjectionImage (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3) (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3}
    (hp : sectionEquation D I P l s) (small : finrank (pairedField D I) K*s≤2) :
    blockField D.a=⊤ ∧ projectedDegree D.a 2 3 := by
  let F := surfaceRatioField (D.a ∘ I)
  let E := blockField D.a
  let _ : FiniteDimensional F K := (surfaceLeftTripleFinite D full I).1
  obtain ⟨δ,degree,product⟩ := surfaceLeftCompleteDegree D full mixed
  have inc : F≤E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact E.div_mem (IntermediateField.subset_adjoin ℂ _ ⟨I j,rfl⟩)
      (IntermediateField.subset_adjoin ℂ _ ⟨I 0,rfl⟩)
  have le : finrank E K≤2 := (IntermediateField.finrank_le_of_le_left inc).trans (by
    rw [pairedLeftProjectionRank D full I hp]; exact small)
  have dvd : finrank E K ∣ 3 := ⟨δ,(three.symm.trans product)⟩
  have eq : finrank E K=1 := ((Nat.dvd_prime Nat.prime_three).mp dvd).resolve_right (by omega)
  rw [three,show finrank (blockField D.a) K=1 from eq,one_mul] at product
  exact ⟨IntermediateField.finrank_eq_one_iff_eq_top.mp eq,product ▸ degree⟩

set_option maxHeartbeats 1000000 in
/-- If the degree of the retained triple is smaller than the degree of
the full surface, the projected surface meets the coordinate centre. -/
theorem surfaceTripleCentreOfDegreeLoss (x : Fin 5 → K) {e : ℕ} (degree : projectedDegree x 2 e)
    (I : Fin 3 ↪ Fin 5) (pivot : x (I 0)≠0)
    (finite : FiniteDimensional (surfaceRatioField (x ∘ I)) K)
    (cone : AlgebraicIndependent ℂ (fun i => Polynomial.C (x (I i))*Polynomial.X))
    (loss : finrank (surfaceRatioField (x ∘ I)) K<e) :
    ∃ z : Fin 5 → ℂ,z≠0 ∧ fibreCentreOnProjectedSurface x z ∧ ∀ i,z (I i)=0 := by
  classical
  by_contra! absent
  let F := surfaceRatioField (x ∘ I)
  let _ : FiniteDimensional F K := finite
  let f := F.val
  let r := finrank F K
  let x' (i : Fin 5) := x i/x (I 0)
  let y := adjoinedCoordinate (x' ∘ I)
  let U := span ℂ (Set.range x')
  let V := span ℂ (Set.range y)
  have yOne : y 0=1 := Subtype.ext (div_self pivot)
  have free (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface x' z) (zeros : ∀ i,z (I i)=0) : z=0 := by
    by_contra live
    have same : fibreCentreOnProjectedSurface x z := by
      intro Q n hom eq
      apply point Q n hom
      rw [show x'=(x (I 0))⁻¹ • x from funext (fun i => div_eq_inv_mul _ _),
        hom.aeval_smul_of_algebra,eq,smul_zero]
    obtain ⟨i,hi⟩ := absent z live same
    exact hi (zeros i)
  obtain ⟨b,powers⟩ := centreFreePowers x' I free
  obtain ⟨c,bound⟩ := finiteBlockHilbertUpper (E := F) (U^b) ((fg_span (Set.finite_range x')).pow b)
    y 0 yOne (adjoinedCoordinateGenerates _)
  have compare (m : ℕ) : biHilbert x (fun _ => 1) (m+b) 0≤r*((c+m+2).choose 2) := by
    rw [biHilbertScaledImage (AlgHom.id ℂ K) Function.injective_id x (fun _ => 1) x' (fun _ => 1) (x (I 0)) 1
      pivot one_ne_zero (fun i => (mul_div_cancel₀ _ pivot).symm) (fun _ => by simp)]
    rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
    change finrank ℂ (U^(m+b) : Submodule ℂ K) ≤ _
    rw [powers]
    have image : (V^m : Submodule ℂ F).map f.toLinearMap=(span ℂ (Set.range (x' ∘ I)))^m := by
      rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp]
      rfl
    have h := bound m
    change finrank ℂ (U^b*(V^m : Submodule ℂ F).map f.toLinearMap : Submodule ℂ K) ≤
      r*finrank ℂ (V^(c+m) : Submodule ℂ F) at h
    have dim : finrank ℂ (V^(c+m) : Submodule ℂ F)=(c+m+2).choose 2 :=
      surfaceRatioHilbert (x ∘ I) pivot cone (c+m)
    rw [image,dim] at h
    exact h
  have lim : Tendsto (fun m : ℕ => 2*(biHilbert x (fun _ => 1) m 0:ℝ)/(m:ℝ)^2)
      atTop (𝓝 (e:ℝ)) := by simpa only [Nat.factorial_two,Nat.cast_ofNat] using degree.2
  have lower : Tendsto (fun m : ℕ => 2*(biHilbert x (fun _ => 1) (m+b) 0:ℝ)/(m:ℝ)^2)
      atTop (𝓝 (e:ℝ)) := by
    simpa only [Nat.one_mul,Nat.cast_one,one_mul,Nat.add_comm b] using shiftedHilbertLimit _ e lim 1 b
  have order := le_of_tendsto_of_tendsto lower (shiftedPlaneHilbertLimit r c) (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast Nat.mul_le_mul_left 2 (compare m))
  exact (not_le_of_gt loss) (by exact_mod_cast order)

private theorem centreOmittedPair (I : Fin 3 ↪ Fin 5) :
    ∃ i j : Fin 5, i≠j ∧ (∀ k,I k≠i) ∧ (∀ k,I k≠j) := by
  classical
  let U : Finset (Fin 5) := univ \ univ.map I
  have card : U.card=2 := by simp [U,card_sdiff_of_subset (subset_univ _)]
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<U.card)
  obtain ⟨j,hj⟩ := card_pos.mp (by rw [card_erase_of_mem hi,card]; decide : 0<(U.erase i).card)
  have ij := (mem_erase.mp hj).1.symm
  have omitted {k : Fin 5} (hk : k∈U) (t : Fin 3) : I t≠k := by
    intro eq
    exact (mem_sdiff.mp hk).2 (eq ▸ mem_map_of_mem I (mem_univ t))
  exact ⟨i,j,ij,omitted hi,omitted (mem_erase.mp hj).2⟩

/-- In both possible linear spans of the cubic left image, no coordinate
centre line is contained in the surface. -/
theorem cubicLeftCentreProper (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 3) (I : Fin 3 ↪ Fin 5) :
    ∃ w : Fin 5 → ℂ,w≠0 ∧ (∀ i,w (I i)=0) ∧ ¬fibreCentreOnProjectedSurface D.a w := by
  classical
  obtain ⟨i,j,ij,omittedI,omittedJ⟩ := centreOmittedPair I
  have onAxis (s t : ℂ) (k : Fin 3) : (Pi.single i s+Pi.single j t : Fin 5 → ℂ) (I k)=0 := by
    simp [omittedI k,omittedJ k]
  by_cases independent : LinearIndependent ℂ D.a
  · by_contra! all
    apply minimalCubicBranchNoCoordinateLine D D.a (Or.inl rfl) independent degree i j ij
    intro s t
    by_cases live : (Pi.single i s+Pi.single j t : Fin 5 → ℂ)=0
    · rw [live]
      let w : Fin 5 → ℂ := Pi.single i 1+Pi.single j 0
      have wn : w≠0 := fun eq => (one_ne_zero : (1:ℂ)≠0) (by simpa [w] using congrFun eq i)
      have on := all w wn (onAxis 1 0)
      intro F n hn van
      have eq := hn.aeval_smul_of_algebra w (0:ℂ)
      rw [on F n hn van,smul_zero,zero_smul] at eq
      exact eq
    · exact all _ live (onAxis s t)
  · have lower := cubicSpanNotPlane D full degree
    have upper : finrank ℂ (span ℂ (Set.range D.a))<5 := by
      by_contra! le
      apply independent
      apply linearIndependent_iff_card_le_finrank_span.mpr
      change 5 ≤ finrank ℂ (span ℂ (Set.range D.a))
      exact le
    obtain ⟨a,live,rel⟩ := linearRelation D full (by omega)
    let P : MvPolynomial (Fin 5) ℂ := ∑ k,C (a k)*X k
    have hom : P.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum univ _ 1
      (fun k _ => isHomogeneous_C_mul_X (a k) k)
    have van : aeval D.a P=0 := by simp only [P,map_sum,map_mul,aeval_C,aeval_X,←Algebra.smul_def]; exact rel
    refine ⟨Pi.single i 1,fun eq => (one_ne_zero : (1:ℂ)≠0) (by simpa using congrFun eq i),?_,fun h => live i ?_⟩
    · simpa only [Pi.single_zero,add_zero] using onAxis 1 (0:ℂ)
    · have z := h P 1 hom van
      simpa [P,Pi.single_apply,mul_ite] using z

/-- Every triple of degree at most two meets the actual cubic image in
a nonempty finite set of projective points. -/
theorem cubicLeftCentreFinite (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3) (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3}
    (hp : sectionEquation D I P l s) (small : finrank (pairedField D I) K*s≤2) :
    ∃ T : Finset (Fin 5 → ℂ), T.Nonempty ∧
      (∀ z ∈ T, z≠0 ∧ fibreCentreOnProjectedSurface D.a z ∧ ∀ i,z (I i)=0) ∧
      ∀ w : Fin 5 → ℂ, w≠0 → fibreCentreOnProjectedSurface D.a w → (∀ i,w (I i)=0) →
        ∃ z ∈ T, ∃ t : ℂ, w=t • z := by
  have degree := (cubicLeftProjectionImage D full mixed three I hp small).2
  obtain ⟨finite,cone⟩ := surfaceLeftTripleFinite D full I
  have loss : finrank (surfaceRatioField (D.a ∘ I)) K<3 := by
    rw [pairedLeftProjectionRank D full I hp]; omega
  obtain ⟨z,zn,zOn,zAxes⟩ := surfaceTripleCentreOfDegreeLoss D.a degree I (D.unitCoords (I 0)).1 finite cone loss
  obtain ⟨w,wn,wAxes,wOff⟩ := cubicLeftCentreProper D full degree I
  obtain ⟨T,pts,cover⟩ := coordinateCentrePointCones (fibreCentreSurfaceIdeal D.a) (fibreCentreSurfaceHomogeneous D.a) I
    ⟨w,wn,wAxes,fun h => wOff ((surfaceConePoints D.a w).mp h)⟩
  obtain ⟨v,hv,_⟩ := cover z ((surfaceConePoints D.a z).mpr zOn) zAxes zn
  exact ⟨T,⟨v,hv⟩,fun y hy => ⟨(pts y hy).1,(surfaceConePoints D.a y).mp (pts y hy).2.2,(pts y hy).2.1⟩,
    fun y yn on axes => cover y ((surfaceConePoints D.a y).mpr on) axes yn⟩

end
end SquareFreeQuintic
