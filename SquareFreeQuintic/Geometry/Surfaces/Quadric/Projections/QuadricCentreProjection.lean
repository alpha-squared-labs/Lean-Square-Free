/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.ProjectionCentreHilbert
import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicLeftProjection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicSpanEndpoint
import all SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceLeftEndpoint
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Degrees of the actual projections from the two types of centres. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Module MvPolynomial Submodule
open scoped Pointwise Topology
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- A centre point strictly lowers the degree of a projection from a
birational left block. The strictness comes from the Hilbert contribution
of the jets at that point in the actual left image. -/
theorem surfaceLeftCentreDegreeStrict (D : Branch K) (full : fullProjections D 2)
    {e : ℕ} (degree : projectedDegree D.a 2 e) (bir : blockField D.a = ⊤)
    (I : Fin 3 ↪ Fin 5) (w : Fin 5 → ℂ) (live : w ≠ 0)
    (on : fibreCentreOnProjectedSurface D.a w) (centre : ∀ i, w (I i) = 0) :
    finrank (surfaceRatioField (D.a ∘ I)) K < e := by
  obtain ⟨finite, cone⟩ := surfaceLeftTripleFinite D full I
  let _ := finite
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
    by_contra! zero
    exact live (funext zero)
  obtain ⟨c, cp, lower⟩ := surfaceProjectionCentreRank D.a D.normalized.1 bir full.1
    (fun i => (D.unitCoords i).1) I cone w p hp on centre
  let r := finrank (surfaceRatioField (D.a ∘ I)) K
  let G (m : ℕ) := biHilbert D.a (fun _ => 1) m 0
  have hG (m : ℕ) : G m = finrank ℂ ((span ℂ (Set.range D.a))^m : Submodule ℂ K) := by
    change biHilbert D.a (fun _ => 1) m 0 = _
    rw [biHilbert, biMonomialSpanPowers, pow_zero, mul_one]
  have top : Tendsto (fun m : ℕ => 2*(G m:ℝ)/(m:ℝ)^2) atTop (𝓝 (e:ℝ)) := by
    simpa only [G, Nat.factorial_two, Nat.cast_ofNat] using degree.2
  have scale : Tendsto (fun m : ℕ => c*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m cp) tendsto_id
  have padded := ((shiftedHilbertLimit G e top 1 (r-1)).comp scale).const_mul ((c:ℝ)^2)
  have lim : Tendsto (fun m : ℕ => 2*(G (c*m+(r-1)):ℝ)/(m:ℝ)^2) atTop (𝓝 ((c:ℝ)^2*e)) := by
    simp only [Function.comp_apply, Nat.cast_one, one_mul] at padded
    apply padded.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    have cne : (c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr cp.ne'
    have mne : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr mp.ne'
    simp only [Nat.cast_mul, add_comm (r-1) (c*m)]
    field_simp [cne, mne]
  have low : Tendsto (fun m : ℕ => ((2*(r*((c*m+2).choose 2))+m^2 : ℕ):ℝ)/(m:ℝ)^2)
      atTop (𝓝 ((r:ℝ)*(c:ℝ)^2+1)) := by
    apply (quadraticLimit _ (3*(r:ℝ)*c) (2*r)).congr
    intro m
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_choose_two]
    ring
  have bound := le_of_tendsto_of_tendsto low lim (by
    filter_upwards with m
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [hG]
    exact_mod_cast lower m)
  by_contra! large
  have largeR : (e:ℝ) ≤ (r:ℝ) := by exact_mod_cast large
  have monotone := mul_le_mul_of_nonneg_left largeR (sq_nonneg (c:ℝ))
  nlinarith only [bound, monotone]

/-- For the birational quadratic left image, a triple has degree one
exactly when its projection centre contains a point of the surface. -/
theorem quadricLeftProjectionDegreeOneIff (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (cut : sectionEquation D I P l s) :
    finrank (pairedField D I) K * s = 1 ↔
      ∃ w : Fin 5 → ℂ, w ≠ 0 ∧ fibreCentreOnProjectedSurface D.a w ∧ ∀ i, w (I i) = 0 := by
  obtain ⟨finite, cone⟩ := surfaceLeftTripleFinite D full I
  let _ := finite
  rw [← pairedLeftProjectionRank D full I cut]
  constructor
  · intro unit
    exact surfaceTripleCentreOfDegreeLoss D.a degree I (D.unitCoords (I 0)).1 finite cone (by omega)
  · rintro ⟨w, live, on, centre⟩
    have lt := surfaceLeftCentreDegreeStrict D full degree bir I w live on centre
    have pos := finrank_pos (R := surfaceRatioField (D.a ∘ I)) (M := K)
    omega

end
end SquareFreeQuintic
