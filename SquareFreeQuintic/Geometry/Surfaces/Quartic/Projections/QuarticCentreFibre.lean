/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticLeftCentre
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionPostulation
import all SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertColon
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutPoints
import Mathlib.Tactic

/-! Finite right images of fibres over left coordinate centres. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset Module
noncomputable section

/-- A homogeneous section with all nonzero points in one chart has
finite coordinate algebra on that chart. The degree reduction also
accounts for any nilpotents in its ideal. -/
theorem projectiveSectionFiniteChart {r : ℕ} (H : Ideal (MvPolynomial (Fin (r+1)) ℂ))
    (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H) (q : Fin (r+1))
    (away : ∀ w ∈ zeroLocus ℂ H, w q = 0 → w = 0) :
    Module.Finite ℂ (MvPolynomial (Fin r) ℂ ⧸ H.map (TauCeti.dehomogenize (R := ℂ) q).toRingHom) := by
  let U := Ideal.span {X q} ⊔ H
  have origin (w : Fin (r+1) → ℂ) (hw : w ∈ zeroLocus ℂ U) : w = 0 := by
    apply away w (zeroLocus_anti_mono le_sup_right hw)
    simpa only [aeval_X] using hw (X q) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  let _ := finiteOrigin U origin
  let b := finrank ℂ (MvPolynomial (Fin (r+1)) ℂ ⧸ U)
  let δ := TauCeti.dehomogenize (R := ℂ) q
  let J := H.map δ.toRingHom
  let π := Ideal.Quotient.mkₐ ℂ J
  let η := π.comp δ
  let g := Ideal.Quotient.liftₐ H η (fun P hP => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hP))
  let W := (totalSpace b).map π.toLinearMap
  have small (P : MvPolynomial (Fin (r+1)) ℂ) (deg : P.totalDegree ≤ b) : η P ∈ W :=
    ⟨δ P,mem_totalSpace.mpr ((TauCeti.totalDegree_dehomogenize_le q P).trans deg),rfl⟩
  have every (n : ℕ) (P : MvPolynomial (Fin (r+1)) ℂ) (deg : P.totalDegree ≤ n) : η P ∈ W := by
    induction n generalizing P with
    | zero => exact small P (deg.trans (Nat.zero_le b))
    | succ n ih =>
      by_cases bound : n < b
      · exact small P (deg.trans bound)
      · obtain ⟨L,eq⟩ := fibreCentreFiniteCutoff U b le_rfl (Ideal.Quotient.mk U P)
        have fit : L.val.totalDegree ≤ b := mem_totalSpace.mp L.property
        have deg' : (P-L.val).totalDegree ≤ n+1 := (totalDegree_sub ..).trans
          (max_le deg (fit.trans (Nat.le_succ_of_le (Nat.le_of_not_gt bound))))
        have eq' : Ideal.Quotient.mk U L.val = Ideal.Quotient.mk U P := eq
        have mem : P-L.val ∈ U := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,eq',sub_self])
        obtain ⟨s,ds,rel⟩ := truncatedFactor H hom (isHomogeneous_X ℂ q) n deg' mem
        have changeDegree : η s = η P - η L.val := by
          have h := congrArg g rel
          change π (δ (X q*s)) = π (δ (P-L.val)) at h
          change π (δ s) = π (δ P) - π (δ L.val)
          simpa only [map_mul,map_sub,δ,TauCeti.dehomogenize_X,Fin.insertNth_apply_same,map_one,one_mul] using h
        rw [show η P = η s + η L.val by rw [changeDegree,sub_add_cancel]]
        exact W.add_mem (ih s ds) (small _ fit)
  let _ := totalSpace_finite (n := r) (K := ℂ) b
  apply Module.Finite.of_surjective (π.toLinearMap.domRestrict (totalSpace b))
  intro w
  have mem : w ∈ W := by
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective w
    have h := every _ (rename q.succAbove P) le_rfl
    have eq : η (rename q.succAbove P) = π P := congrArg π (TauCeti.dehomogenize_rename_succAbove q P)
    exact eq ▸ h
  obtain ⟨P,hP,eq⟩ := mem
  exact ⟨⟨P,hP⟩,eq⟩

private theorem surfaceConePoints {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (w : Fin 5 → ℂ) :
    w ∈ zeroLocus ℂ (fibreCentreSurfaceIdeal x) ↔ fibreCentreOnProjectedSurface x w := by
  constructor
  · intro hw P n hom van
    exact hw P ((fibreCentreSurfaceEquation x P hom).mpr van)
  · intro hw P hp
    change aeval w P = 0
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum]
    apply Finset.sum_eq_zero
    intro n _
    have hom := homogeneousComponent_isHomogeneous n P
    exact hw _ _ hom ((fibreCentreSurfaceEquation x _ hom).mp (fibreCentreSurfaceHomogeneous x P hp n))

variable {K : Type} [Field K] [Algebra ℂ K]

/-- With equal right endpoints in the quartic double orbit, imposing
two right coordinate zeros leaves finitely many projective points,
each represented in the prescribed live chart. -/
theorem quarticRightPairFibreFinite (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (i j q : Fin 5) (ij : i ≠ j) (iq : i ≠ q) (jq : j ≠ q) :
    Set.Finite {w : Fin 5 → ℂ | fibreCentreOnProjectedSurface D.b w ∧ w i = 0 ∧ w j = 0 ∧ w q = 1} := by
  classical
  let S := fibreCentreSurfaceIdeal D.b
  let G := S ⊔ Ideal.span {X i}
  let H := G ⊔ Ideal.span {X j}
  let δ := TauCeti.dehomogenize (R := ℂ) q
  let J := H.map δ.toRingHom
  have away (w : Fin 5 → ℂ) (hw : w ∈ zeroLocus ℂ H) (wq : w q = 0) : w = 0 := by
    have wi : w i = 0 := by
      simpa only [aeval_X] using hw (X i)
        (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have wj : w j = 0 := by
      simpa only [aeval_X] using hw (X j) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have point := (surfaceConePoints D.b w).mp (zeroLocus_anti_mono (le_sup_left.trans le_sup_left : S ≤ H) hw)
    exact quarticRightThreeCoordinatesZero D full mixed rightFour rows w point ij iq jq wi wj wq
  have hom := fibreCentreLinearCutHomogeneous G
    (fibreCentreLinearCutHomogeneous S (fibreCentreSurfaceHomogeneous D.b) (X i) (isHomogeneous_X ..))
    (X j) (isHomogeneous_X ..)
  let _ : Module.Finite ℂ (MvPolynomial (Fin 4) ℂ ⧸ J) := projectiveSectionFiniteChart H hom q away
  obtain ⟨pts,cover,_⟩ := planeAffineIdealPoints J
  apply (pts.finite_toSet.image (q.insertNth 1)).subset
  rintro w ⟨point,wi,wj,wq⟩
  let a (k : Fin 4) := w (q.succAbove k)
  have chart : q.insertNth 1 a = w := by
    funext k
    cases k using Fin.succAboveCases q with
    | x => simpa only [Fin.insertNth_apply_same] using wq.symm
    | p k => exact Fin.insertNth_apply_succAbove ..
  refine ⟨a, (cover _).mpr ?_, chart⟩
  have hz : H ≤ RingHom.ker (aeval w).toRingHom := by
    refine sup_le (sup_le ((surfaceConePoints D.b w).mpr point) ?_) ?_
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((aeval_X w i).trans wi))
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((aeval_X w j).trans wj))
  apply Ideal.map_le_iff_le_comap.mpr
  intro P hP
  apply (mem_vanishingIdeal_singleton_iff a _).mpr
  change aeval a (TauCeti.dehomogenize q P) = 0
  rw [TauCeti.aeval_dehomogenize,chart]
  exact hz hP

/-- At a left centre with two live coordinates and two vanishing
coordinates, the cofactor image of the graph fibre is finite in each
normalization of the right block. -/
theorem quarticLeftCentreRightFibreFinite (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1)
    (z : Fin 5 → ℂ) {i j s t : Fin 5} (ij : i ≠ j) (st : s ≠ t)
    (zi : z i ≠ 0) (zj : z j ≠ 0) (zs : z s = 0) (zt : z t = 0) (q : Fin 5) :
    Set.Finite {w : Fin 5 → ℂ | w q = 1 ∧ ∀ P : BiPoly 5,
      aeval (Sum.elim (fun k => D.a k/D.a i) (fun k => D.b k/D.b q)) P = 0 →
      aeval (Sum.elim (fun k => z k/z i) w) P = 0} := by
  let z' (k : Fin 5) := z k/z i
  have getZeros (w : Fin 5 → ℂ) (lift : ∀ P : BiPoly 5,
      aeval (Sum.elim (fun k => D.a k/D.a i) (fun k => D.b k/D.b q)) P = 0 →
      aeval (Sum.elim z' w) P = 0) : w i = 0 ∧ w j = 0 := by
    have zeros := zeroProductsOfChart D lift st (show z' s = 0 by simp [z',zs]) (show z' t = 0 by simp [z',zt])
    exact ⟨(mul_eq_zero.mp (zeros i)).resolve_left (pow_ne_zero _ (div_ne_zero zi zi)),
      (mul_eq_zero.mp (zeros j)).resolve_left (pow_ne_zero _ (div_ne_zero zj zi))⟩
  by_cases hi : i = q
  · refine Set.finite_empty.subset ?_
    rintro w ⟨unit,lift⟩
    exact (one_ne_zero (unit.symm.trans (hi ▸ (getZeros w lift).1))).elim
  by_cases hj : j = q
  · refine Set.finite_empty.subset ?_
    rintro w ⟨unit,lift⟩
    exact (one_ne_zero (unit.symm.trans (hj ▸ (getZeros w lift).2))).elim
  apply (quarticRightPairFibreFinite D full mixed rightFour rows i j q ij hi hj).subset
  rintro w ⟨unit,lift⟩
  exact ⟨rightPointOfChart D lift,(getZeros w lift).1,(getZeros w lift).2,unit⟩

end
end SquareFreeQuintic
