/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.ProjectionCentreHilbert
public import SquareFreeQuintic.Geometry.Projections.PairedRightProjectionRank
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Strictness at a right projection centre of the actual branch. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial Submodule Module
open scoped Pointwise Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The right endpoint of a birational right-linear triple is bounded by
the field degree of the two retained right ratios. -/
theorem birationalRightProjectionRank (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (hp : birationalSection D I P l 1) :
    let E := blockField D.b
    let b : Fin 3 → E := adjoinedCoordinate D.b ∘ I
    let F : IntermediateField ℂ E := surfaceRatioField b
    2*l ≤ finrank F E * finrank E K := by
  have rank : finrank (pairedField D I) K = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr hp.2
  simpa only [rank,one_mul] using pairedRightProjectionRank D full I hp.1

set_option maxHeartbeats 1500000 in
/-- A right centre point makes the degree of the retained right ratios
strictly smaller than the right Hilbert endpoint of the branch. -/
theorem surfaceRightCentreRankStrict (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (I : Fin 3 ↪ Fin 5)
    (z : Fin 5 → ℂ) (live : z≠0) (point : fibreCentreOnProjectedSurface D.b z)
    (centre : ∀ i,z (I i)=0) :
    let E := blockField D.b
    let b : Fin 3 → E := adjoinedCoordinate D.b ∘ I
    let F : IntermediateField ℂ E := surfaceRatioField b
    finrank F E * finrank E K < d 2 := by
  classical
  intro E b F
  let x : Fin 5 → E := adjoinedCoordinate D.b
  obtain ⟨fE,fF,cone⟩ := surfaceRightProjectionFields D full I
  let _ : FiniteDimensional E K := fE
  let _ : FiniteDimensional F E := fF
  have xp (i : Fin 5) : x i≠0 := fun h => (D.unitCoords i).2 (congrArg Subtype.val h)
  obtain ⟨p,pn⟩ : ∃ p,z p≠0 := by
    by_contra! h
    exact live (funext h)
  have pt : fibreCentreOnProjectedSurface x z := by
    intro Q n hd h
    apply point Q n hd
    have val := congrArg E.val h
    rwa [MvPolynomial.comp_aeval_apply,map_zero] at val
  obtain ⟨c,cp,lower⟩ := @surfaceProjectionCentreRank E _ _ x (Subtype.ext D.normalized.2)
    (adjoinedCoordinateGenerates D.b) full.2.2.1 xp I fF cone z p pn pt centre
  let e := finrank E K
  let t := finrank F E
  let V := span ℂ (Set.range x)
  let f := IsScalarTower.toAlgHom ℂ E K
  have gen : IntermediateField.adjoin E (Set.range D.a)=⊤ := by
    let A := IntermediateField.adjoin E (Set.range D.a)
    have all : IntermediateField.adjoin ℂ (Set.range D.a ∪ Set.range D.b) ≤ A.restrictScalars ℂ := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact IntermediateField.subset_adjoin E _ (Set.mem_range_self _)
      · exact A.algebraMap_mem (x i)
    apply top_unique
    rw [D.generated] at all
    exact fun v _ => all (show v∈⊤ from trivial)
  have image (n : ℕ) : (V^n : Submodule ℂ E).map f.toLinearMap=(span ℂ (Set.range D.b))^n := by
    rw [Submodule.map_pow,Submodule.map_span,←Set.range_comp]
    rfl
  have ranks (u v : ℕ) (large : e-1≤u) :
      e*finrank ℂ (V^v : Submodule ℂ E)≤biHilbert D.a D.b u v := by
    let _ : Module.Finite ℂ (V^v : Submodule ℂ E) := Module.Finite.of_fg ((fg_span (Set.finite_range x)).pow v)
    have h := finiteBlockHilbertLower D.a 0 D.normalized.1 gen (V^v) u large
    rw [image,←biMonomialSpanPowers] at h
    exact h
  have weighted (B : ℕ) (Bp : 0<B) :
      (e:ℝ)*(t*((c:ℝ)*B)^2+B^2) ≤ mixedVolume 2 d 1 (c*B) := by
    let n (m : ℕ) := c*(B*m)+(t-1)
    have nlim : Tendsto (fun m : ℕ => (n m:ℝ)/(m:ℝ)) atTop (𝓝 ((c*B:ℕ):ℝ)) := by
      have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h := (inv.const_mul ((t-1:ℕ):ℝ)).const_add ((c*B:ℕ):ℝ)
      simp only [mul_zero,add_zero] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m pos
      have nz : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
      dsimp only [n]
      push_cast
      field_simp [nz]
    have mlim : Tendsto (fun m : ℕ => (m:ℝ)/(m:ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m pos
      exact (div_self (Nat.cast_ne_zero.mpr pos.ne')).symm
    have top := mixedDegreesMovingLimit D mixed id n one_pos (by positivity : 0<((c*B:ℕ):ℝ)) mlim nlim
    have base : Tendsto (fun m : ℕ =>
          ((e:ℝ)*(2*((t*((c*(B*m)+2).choose 2):ℕ):ℝ)+((B*m:ℕ):ℝ)^2))/(m:ℝ)^2)
        atTop (𝓝 ((e:ℝ)*(t*((c:ℝ)*B)^2+B^2))) := by
      apply (quadraticLimit _ ((e:ℝ)*t*3*c*B) (2*(e:ℝ)*t)).congr
      intro m
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_choose_two]
      ring
    have top' : Tendsto (fun m : ℕ => 2*(biHilbert D.a D.b m (n m):ℝ)/(m:ℝ)^2)
        atTop (𝓝 (mixedVolume 2 d 1 (c*B))) := by
      simpa only [id_eq,Nat.factorial,show (2:ℕ)*1=2 by decide,Nat.cast_ofNat,Nat.cast_mul] using top
    apply le_of_tendsto_of_tendsto base top'
    filter_upwards [eventually_ge_atTop (e-1)] with m hm
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have jets : 2*(t*((c*(B*m)+2).choose 2))+(B*m)^2 ≤
        2*finrank ℂ (V^(n m) : Submodule ℂ E) := lower (B*m)
    have count := Nat.mul_le_mul_left 2 (ranks m (n m) hm)
    rw [Nat.mul_left_comm 2 e] at count
    exact_mod_cast (Nat.mul_le_mul_left e jets).trans count
  have last :
      (e:ℝ)*(t*(c:ℝ)^2+1) ≤ (d 2:ℝ)*(c:ℝ)^2 := by
    apply le_of_tendsto_of_tendsto (quadraticLimit ((e:ℝ)*(t*(c:ℝ)^2+1)) 0 0)
      (quadraticLimit ((d 2:ℝ)*(c:ℝ)^2) (2*d 1*c) (d 0))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hb
    have h := weighted B hb
    norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose] at h
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [h]
  have strict : t*e < d 2 := by
    by_contra! small
    have a : (d 2:ℝ)≤(t:ℝ)*e := by exact_mod_cast small
    have b := mul_le_mul_of_nonneg_right a (sq_nonneg (c:ℝ))
    have ep : 0<(e:ℝ) := by exact_mod_cast (finrank_pos (R := E) (M := K))
    nlinarith only [last,b,ep]
  exact strict

/-- The right endpoint is strict in the presence of a centre point. The
coefficient includes the actual degree of the paired projection. -/
theorem surfaceRightProjectionCentreStrict (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s)
    (z : Fin 5 → ℂ) (live : z≠0) (point : fibreCentreOnProjectedSurface D.b z)
    (centre : ∀ i,z (I i)=0) :
    2*(finrank (pairedField D I) K*l) < d 2 :=
  (pairedRightProjectionRank D full I hp).trans_lt
    (surfaceRightCentreRankStrict D full mixed I z live point centre)

/-- The strict endpoint inequality for a birational right-linear triple. -/
theorem surfaceRightProjectionStrict (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (I : Fin 3 ↪ Fin 5) {l : ℕ} {P : BiPoly 3} (hp : birationalSection D I P l 1)
    (z : Fin 5 → ℂ) (live : z≠0) (point : fibreCentreOnProjectedSurface D.b z)
    (centre : ∀ i,z (I i)=0) :
    2*l < d 2 := by
  have rank : finrank (pairedField D I) K = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr hp.2
  simpa only [rank,one_mul] using surfaceRightProjectionCentreStrict D full mixed I hp.1 z live point centre

/-- Equality at the right endpoint excludes all projective centre points
of the given triple on the actual right image. -/
theorem surfaceRightCentreEmptyOfEqualEndpoint (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s)
    (endpoint : 2*(finrank (pairedField D I) K*l) = d 2)
    (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.b z)
    (centre : ∀ i,z (I i)=0) : z=0 := by
  by_contra h
  exact (ne_of_lt (surfaceRightProjectionCentreStrict D full mixed I hp z h point centre)) endpoint

/-- In the quartic double orbit, equality of the right endpoint rules
out a point with three zero cofactor coordinates on the actual image. -/
theorem quarticRightCentreEmpty (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (rightFour : d 2=4)
    (rows : ∀ I : Fin 3 ↪ Fin 5,∃ P, birationalSection D I P 2 1)
    (z : Fin 5 → ℂ) (point : fibreCentreOnProjectedSurface D.b z)
    (I : Fin 3 ↪ Fin 5) (centre : ∀ i,z (I i)=0) : z=0 := by
  by_contra live
  obtain ⟨P,hP⟩ := rows I
  have h := surfaceRightProjectionStrict D full mixed I hP z live point centre
  omega

end
end SquareFreeQuintic
