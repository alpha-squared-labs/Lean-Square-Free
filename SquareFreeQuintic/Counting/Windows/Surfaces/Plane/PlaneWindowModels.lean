/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneLineOrders
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverWindowBounds
public import SquareFreeQuintic.Counting.Windows.Surfaces.LowSurfaceTilt

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- Restrict the pencil N−θᵢL to one coordinate line. All four
remaining line intersections occur with order at least v on L. -/
theorem planeCoordinatePencilDegree {R : Type*} [CommRing R] [Algebra ℂ R]
    (res : R →ₐ[ℂ] ℂ[X]) (a : Fin 5 → R) (θ : Fin 5 → ℂ) (roots : Function.Injective θ)
    (N L : R) (v g : ℕ) (power : ∀ i, a i^v ∣ N-algebraMap ℂ R (θ i)*L)
    (line : res (a 0)=0) (p : Fin 4 → ℂ) (distinct : Function.Injective p)
    (points : ∀ j, X-C (p j) ∣ res (a j.succ)) (primitive : ¬(res N=0 ∧ res L=0))
    (degree : (res L).natDegree ≤ g) : 4*v ≤ g := by
  rcases eq_or_ne v 0 with rfl | nz
  · simp
  have scalar (x : ℂ) : res (algebraMap ℂ R x)=C x := res.commutes x
  have image (i) := _root_.map_dvd res.toRingHom (power i)
  simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_pow,map_sub,map_mul,scalar] at image
  have onLine := image 0
  rw [line,zero_pow nz,zero_dvd_iff,sub_eq_zero] at onLine
  have live : res L ≠ 0 := fun h => primitive ⟨by rw [onLine,h,mul_zero],h⟩
  have factors (j : Fin 4) : (X-C (p j))^v ∣ res L := by
    have bound := (pow_dvd_pow_of_dvd (points j) v).trans (image j.succ)
    rw [onLine,← sub_mul,← map_sub] at bound
    exact ((isUnit_C.mpr (sub_ne_zero.mpr (roots.ne j.succ_ne_zero.symm)).isUnit)).dvd_mul_left.mp bound
  have prod := Fintype.prod_dvd_of_coprime (s := fun j : Fin 4 => (X-C (p j))^v)
    (fun _ _ ne => (pairwise_coprime_X_sub_C distinct ne).pow) factors
  have lower := (natDegree_le_of_dvd prod live).trans degree
  simpa [natDegree_prod _ _ (fun i _ => pow_ne_zero v (X_sub_C_ne_zero (p i))),natDegree_pow,
    Nat.mul_comm] using lower

/-- The volume and horizontal degree of every plane
row, and the four line-intersection orders. -/
theorem planeWindowIntersections (l v g h d : ℕ) (degree : g+2=l+3*min v 2)
    (positive : 0<g) (lines : 4*v ≤ g) (mixed : h+2*min v 2=l+6)
    (right : d+12*min v 2=6*l+12) :
    let B := mixedVolume 2 (middleModelDegree 1 h d) 1 (1/2)
    3 ≤ l ∧ (l=3 → 19/2 ≤ B) ∧ (l=4 → 2 ≤ v → v=2 ∧ B=10) ∧
      (l=4 → v ≤ 1 → 15 ≤ B) ∧ (l=5 → 25/2 ≤ B) ∧ (6 ≤ l → 56 ≤ 4+4*h+d) := by
  intro B
  have vol : 4*B=4+4*h+(d:ℝ) := by dsimp [B]; rw [middleModelVolume]; norm_num; ring
  have cases : 3 ≤ l ∧ (l=3 → 38 ≤ 4+4*h+d) ∧ (l=4 → 2 ≤ v → v=2 ∧ 4+4*h+d=40) ∧
      (l=4 → v ≤ 1 → 60 ≤ 4+4*h+d) ∧ (l=5 → 50 ≤ 4+4*h+d) ∧ (6 ≤ l → 56 ≤ 4+4*h+d) := by
    by_cases small : v ≤ 2
    · rw [min_eq_left small] at *; omega
    · rw [min_eq_right (by omega : 2 ≤ v)] at *; omega
  obtain ⟨low,three,four,small,five,large⟩ := cases
  have lower (n : ℕ) (hn : n ≤ 4+4*h+d) : (n:ℝ) ≤ 4*B := by rw [vol]; exact_mod_cast hn
  refine ⟨low,fun hl => ?_,fun hl hv => ?_,fun hl hv => ?_,fun hl => ?_,large⟩
  · have bound := lower 38 (three hl); norm_num at bound; linarith
  · obtain ⟨vv,deg⟩ := four hl hv
    have bound : (4:ℝ)+4*h+d=40 := by exact_mod_cast deg
    exact ⟨vv,by linarith⟩
  · have bound := lower 60 (small hl hv); norm_num at bound; linarith
  · have bound := lower 50 (five hl); norm_num at bound; linarith

/-- All four real plane cuts with the actual mixed volume and filtration.
At λ=5 any positive order below the slice bound is allowed. -/
theorem planeWindowFixedBudgets (h d : ℕ) :
    let V := mixedVolume 2 (middleModelDegree 1 h d)
    let B := V 1 (1/2)
    let w : ℝ := 0.15605
    let cost := fun z D => jointThreshold 2 B (1/2) (1-z) (filtrationMean V (1/2)) w D
    (19/2 ≤ B → cost (5*w) (6*w) < 0.0837) ∧
    (10 ≤ B → cost (3/8) (3/8+3*w) < 0.0837) ∧
    (15 ≤ B → cost (6*w) (8*w) < 0.0837) ∧
    (25/2 ≤ B → ∀ D, 0<D → D ≤ max (9*w) (1+3*w) → cost 1 D < 0.0837) := by
  intro V B w cost
  have pos : 0<B := by dsimp [B,V]; rw [middleModelVolume]; positivity
  have mean : filtrationMean V (1/2)=1/6 := by convert filtrationMeanHalf 2 _ pos using 1; norm_num
  have row (z D v q : ℝ) (dp : 0<D) (zp : 0 ≤ z) (vp : 0 ≤ v) (qp : 0 ≤ q)
      (vol : v^2 ≤ B) (saving : q^2*D ≤ z)
      (margin : (3/2)*(1/2-(1-z)/6) < (0.0837+w*q)*v) : cost z D < 0.0837 := by
    dsimp only [cost]; rw [mean]
    simpa only [Real.one_rpow,div_one] using windowThresholdFromPowers 2 B (1/2) (1-z) (1/6) w D 1
      0.0837 (1/2-(1-z)/6) v q 1 (by decide) pos dp zero_lt_one (by linarith) (by norm_num [w])
      (by norm_num) vp qp zero_le_one vol (by linarith) (by norm_num) (by linarith) (by norm_num at margin ⊢; linarith)
  refine ⟨fun b => ?_,fun b => ?_,fun b => ?_,fun b D dp bound => ?_⟩
  · apply row _ _ 3.082 0.912 <;> norm_num [w] at *; linarith
  · apply row _ _ 3.16227 0.66690 <;> norm_num [w] at *; linarith
  · apply row _ _ 3.872 0.866 <;> norm_num [w] at *; linarith
  · apply row _ _ 3.535 0.825 <;> norm_num [w] at * <;> linarith

/-- At λ=2 on the double plane, gives the full volume at t=3/10.
gives the filtration bound without an additional hypothesis
on the branch. The original heights are uniform in η. -/
theorem planeCoverLowQuadraticBudget (h d : ℕ) (hh : 8 ≤ h) (hd : 4 ≤ d)
    (η : ℝ) (upper : η ≤ 1.2501) :
    let V := mixedVolume 2 (middleModelDegree 2 h d)
    let t : ℝ := 3/10
    let w : ℝ := 0.15605
    179/25 ≤ V 1 t ∧ 1/10 ≤ filtrationMean V t ∧
      jointThreshold 2 (V 1 t) ((η+t*(5-2*η))/5) (1-6*w) (filtrationMean V t) w (7*w) < 0.0837 := by
  intro V t w
  have volume : 179/25 ≤ V 1 t := by
    dsimp [V,t]; rw [middleModelVolume]; norm_num
    linarith [show (8:ℝ) ≤ h by exact_mod_cast hh,show (4:ℝ) ≤ d by exact_mod_cast hd]
  have positive : 0 < V 1 t := by linarith
  have mean : 1/10 ≤ filtrationMean V t := by
    dsimp [V,t]; rw [middleModelFiltrationMean _ _ _ _ (by norm_num) (by positivity)]
    norm_num; positivity
  have hg : (1-6*w)*(1/10) ≤ (1-6*w)*filtrationMean V t :=
    mul_le_mul_of_nonneg_left mean (by norm_num [w])
  refine ⟨volume,mean,?_⟩
  simpa only [Real.one_rpow,div_one] using windowThresholdFromPowers 2 (V 1 t) ((η+t*(5-2*η))/5)
    (1-6*w) (filtrationMean V t) w (7*w) 1 0.0837 (0.400008-(1-6*w)/10) 2.675 0.925 1
    (by decide) positive (by norm_num [w]) zero_lt_one (by norm_num [w]) (by norm_num [w])
    (by norm_num) (by norm_num) (by norm_num) zero_le_one (by linarith) (by norm_num [w]) (by norm_num)
    (by dsimp [t]; linarith) (by norm_num [w])

/-- A full horizontal degree at least 56 covers both windows, with the
actual shifted short-lattice weights on every layer. It covers degree 62
for the double plane and degree 70 for the bilinear surface as well. -/
theorem planeWindowHorizontalBudget (d : ℕ → ℕ) (η j : ℝ) (hj : 0 ≤ j)
    (degree : 56 ≤ mixedVolume 2 d 2 1) :
    shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
      (leftWindowGridWeight (5-2*η)+j) (1/2) < 0.0837+j := by
  have scale := mixedVolume_homogeneous 2 d 2 1 (1/2)
  norm_num at scale
  have vp : 0 < mixedVolume 2 d 1 (1/2) := by linarith
  rw [shortLatticeThresholdHalf 2 (by decide) d _ _ vp]
  simp only [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
  have rad : 7.48 ≤ Real.sqrt (mixedVolume 2 d 2 1) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ mixedVolume 2 d 2 1 by linarith),Real.sqrt_nonneg (mixedVolume 2 d 2 1)]
  apply (div_lt_iff₀ (by linarith)).mpr
  dsimp [leftWindowGridWeight]
  nlinarith [mul_le_mul_of_nonneg_left rad (show 0 ≤ 0.0837+j by linarith)]

end
end SquareFreeQuintic
