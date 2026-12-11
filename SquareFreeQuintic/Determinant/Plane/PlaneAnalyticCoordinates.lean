/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneCoordinateChart
public import SquareFreeQuintic.Counting.Grids.DirectionCharts
import Mathlib.Analysis.Analytic.Constructions

/-! The normalized full coordinates on the three-variable plane chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset
noncomputable section

/-- The five linear forms evaluated at the three selected coordinates
(1,u,v). The third free variable is the time coordinate z. -/
def planeChartLinear (C : Matrix (Fin 5) (Fin 3) ℂ) (t : Fin 3 → ℂ) (i : Fin 5) : ℂ :=
  C i 0 + C i 1*t 0 + C i 2*t 1

/-- Both blocks in the normalization at global index zero. -/
def planeChartRatios (C : Matrix (Fin 5) (Fin 3) ℂ) (θ : Fin 5 → ℂ) (t : Fin 3 → ℂ) :
    (Fin 5 → ℂ) × (Fin 5 → ℂ) :=
  let a := planeChartLinear C t
  (fun i => a i/a 0, fun i => ((1-θ i*t 2)/(1-θ 0*t 2))*(a 0/a i)^2)

/-- The same chart chosen once for the plane recovers both blocks at
every incidence point with the indicated denominators nonzero. -/
theorem planeIncidenceCoordinateChart (A : Matrix (Fin 5) (Fin 3) ℂ) (rank : A.rank=3)
    (θ : Fin 5 → ℂ) :
    ∃ s : Fin 3 ↪ Fin 5, ∃ C : Matrix (Fin 5) (Fin 3) ℂ,
      (A.submatrix s id).det ≠ 0 ∧ C.submatrix s id = 1 ∧ (∀ i j, ‖C i j‖ ≤ 1) ∧
      ∀ (x : Fin 3 → ℂ) (b : Fin 5 → ℂ) (z scale : ℂ),
        let a := A.mulVec x
        (∀ i, a i ≠ 0) → b 0 ≠ 0 → 1-θ 0*z ≠ 0 →
        (∀ i, a i^2*b i=scale*(1-θ i*z)) →
        let t := ![a (s 1)/a (s 0), a (s 2)/a (s 0), z]
        (∀ i, planeChartLinear C t i = a i/a (s 0)) ∧
        planeChartRatios C θ t = (fun i => a i/a 0, fun i => b i/b 0) := by
  obtain ⟨s,C,det,ident,bound,recover,_⟩ := planeUniformCoordinateChart A rank
  refine ⟨s,C,det,ident,bound,?_⟩
  intro x b z scale a live b0 den inc t
  have row (i) : planeChartLinear C t i = a i/a (s 0) := by
    have h := congrFun (recover x) i
    change ∑ j, C i j * a (s j) = a i at h
    rw [Fin.sum_univ_three] at h
    dsimp [planeChartLinear,t]
    field_simp [live (s 0)]
    linear_combination h
  refine ⟨row, ?_⟩
  apply Prod.ext
  · funext i
    change planeChartLinear C t i/planeChartLinear C t 0 = _
    rw [row,row]
    field_simp [live]
  · funext i
    change ((1-θ i*z)/(1-θ 0*z))*(planeChartLinear C t 0/planeChartLinear C t i)^2 = _
    rw [row,row,← directionIncidenceRatios (live 0) b0 den inc i]
    field_simp [live]

private theorem chartAnalytic (C : Matrix (Fin 5) (Fin 3) ℂ) (θ : Fin 5 → ℂ) (t : Fin 3 → ℂ)
    (a : ∀ i, planeChartLinear C t i ≠ 0) (root : 1-θ 0*t 2≠0) :
    AnalyticAt ℂ (planeChartRatios C θ) t := by
  have coord (j : Fin 3) : AnalyticAt ℂ (fun v : Fin 3 → ℂ => v j) t :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt _
  have lin (i) : AnalyticAt ℂ (fun v => planeChartLinear C v i) t := by
    exact (analyticAt_const.add (analyticAt_const.mul (coord 0))).add (analyticAt_const.mul (coord 1))
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro i
    exact (lin i).div (lin 0) (a 0)
  · apply AnalyticAt.pi
    intro i
    have r (j : Fin 5) : AnalyticAt ℂ (fun v : Fin 3 → ℂ => 1-θ j*v 2) t :=
      analyticAt_const.sub (analyticAt_const.mul (coord 2))
    exact ((r i).div (r 0) root).mul (((lin 0).div (lin i) (a i)).pow 2)

/-- A common complex polydisc radius and bound works for
all balanced charts with the prescribed uniform bounds. -/
theorem planeUniformAnalyticRatios (θ : Fin 5 → ℂ) (R δ : ℝ) (radius : 0 ≤ R) (margin : 0 < δ) :
    ∃ r B : ℝ, 0 < r ∧ ∀ (C : Matrix (Fin 5) (Fin 3) ℂ) (p : Fin 3 → ℂ),
      (∀ i j, ‖C i j‖ ≤ 1) → ‖p‖ ≤ R →
      (∀ i, δ ≤ ‖planeChartLinear C p i‖) → δ ≤ ‖1-θ 0*p 2‖ →
      ∀ q, dist q p ≤ r → AnalyticAt ℂ (planeChartRatios C θ) q ∧
        (∀ i, ‖(planeChartRatios C θ q).1 i‖ ≤ B) ∧ (∀ i, ‖(planeChartRatios C θ q).2 i‖ ≤ B) := by
  let r := min 1 (δ/(2*(2+‖θ 0‖)))
  let L := (1+2*(R+1))/(δ/2)
  let T := (1+‖θ‖*(R+1))/(δ/2)
  have denPos : 0 < 2*(2+‖θ 0‖) := by positivity
  have rp : 0 < r := lt_min (by norm_num) (div_pos margin denPos)
  have step : r * (2*(2+‖θ 0‖)) ≤ δ := (le_div_iff₀ denPos).mp (min_le_right ..)
  have four : 2*r ≤ δ/2 := by nlinarith [mul_nonneg rp.le (norm_nonneg (θ 0))]
  have theta : ‖θ 0‖*r ≤ δ/2 := by nlinarith
  have half : 0 < δ/2 := by positivity
  refine ⟨r,max L (T*L^2),rp,?_⟩
  intro C p coeff bounded balanced root q hq
  have diff (j : Fin 3) : ‖q j-p j‖ ≤ r := by
    simpa [dist_eq_norm] using (dist_le_pi_dist q p j).trans hq
  have box (j : Fin 3) : ‖q j‖ ≤ R+1 := by
    have h := (norm_sub_norm_le (q j) (p j)).trans (diff j)
    have pp := (norm_le_pi_norm p j).trans bounded
    have rr : r≤1 := min_le_left ..
    linarith
  have term (i j) (z : ℂ) : ‖C i j*z‖ ≤ ‖z‖ := by
    rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right (coeff i j) (norm_nonneg z)
  have drift (i) : ‖planeChartLinear C q i-planeChartLinear C p i‖ ≤ 2*r := by
    rw [show planeChartLinear C q i-planeChartLinear C p i =
      C i 1*(q 0-p 0)+C i 2*(q 1-p 1) by unfold planeChartLinear; ring]
    exact (norm_add_le ..).trans (by linarith [(term i 1 _).trans (diff 0),(term i 2 _).trans (diff 1)])
  have lower (i) : δ/2 ≤ ‖planeChartLinear C q i‖ := by
    have d := norm_sub_norm_le (planeChartLinear C p i) (planeChartLinear C q i)
    rw [norm_sub_rev] at d
    linarith [balanced i,(drift i).trans four]
  have upper (i) : ‖planeChartLinear C q i‖ ≤ 1+2*(R+1) := by
    unfold planeChartLinear
    have first := (term i 1 _).trans (box 0)
    have second := (term i 2 _).trans (box 1)
    exact (norm_add_le ..).trans (by linarith [norm_add_le (C i 0) (C i 1*q 0),coeff i 0])
  have rootLow : δ/2 ≤ ‖1-θ 0*q 2‖ := by
    have d := norm_sub_norm_le (1-θ 0*p 2) (1-θ 0*q 2)
    rw [show (1-θ 0*p 2)-(1-θ 0*q 2)=θ 0*(q 2-p 2) by ring,norm_mul] at d
    linarith [(mul_le_mul_of_nonneg_left (diff 2) (norm_nonneg (θ 0))).trans theta]
  have ratio (i j) : ‖planeChartLinear C q i / planeChartLinear C q j‖ ≤ L := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) (upper i) half (lower j)
  have rootRatio (i) : ‖(1-θ i*q 2)/(1-θ 0*q 2)‖ ≤ T := by
    rw [norm_div]
    apply div_le_div₀ (by positivity) _ half rootLow
    apply (norm_sub_le ..).trans
    rw [norm_one,norm_mul]
    exact add_le_add_right (mul_le_mul (norm_le_pi_norm θ i) (box 2) (norm_nonneg _) (norm_nonneg _)) _
  refine ⟨chartAnalytic C θ q (fun i => norm_pos_iff.mp (half.trans_le (lower i)))
    (norm_pos_iff.mp (half.trans_le rootLow)), fun i => (ratio i 0).trans (le_max_left ..), fun i => ?_⟩
  apply le_trans _ (le_max_right ..)
  change ‖_ * _^2‖ ≤ T*L^2
  rw [norm_mul,norm_pow]
  exact mul_le_mul (rootRatio i) (pow_le_pow_left₀ (norm_nonneg _) (ratio 0 i) _) (by positivity)
    (by dsimp [T]; positivity)

/-- The common radius and bound specialize to the actual balanced
incidence points, uniformly over all moving planes containing their
left coordinates. The three variables are two ratios and time. -/
theorem planeBalancedCoordinateChart (θ : Fin 5 → ℂ) (D Z : ℝ) (balanced : 1 ≤ D) :
    ∃ r B : ℝ, 0<r ∧ ∀ (A : Matrix (Fin 5) (Fin 3) ℂ), A.rank=3 →
      ∃ s : Fin 3 ↪ Fin 5, ∃ C : Matrix (Fin 5) (Fin 3) ℂ,
        C.submatrix s id=1 ∧ (∀ i j, ‖C i j‖ ≤ 1) ∧
        ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ) (p : PairedDirectionPoint U V θ D),
          let a := U.mulVec (integralDirection p.left)
          a ∈ Set.range A.mulVec → |p.z| ≤ Z →
          let t : Fin 3 → ℂ := ![a (s 1)/a (s 0),a (s 2)/a (s 0),(p.z : ℂ)]
          (∀ i, planeChartLinear C t i = a i/a (s 0)) ∧
          planeChartRatios C θ t = (directionRatios U (integralDirection p.left),
            directionRatios V (integralDirection p.right)) ∧
          ∀ q, dist q t ≤ r → AnalyticAt ℂ (planeChartRatios C θ) q ∧
            (∀ i, ‖(planeChartRatios C θ q).1 i‖ ≤ B) ∧
            (∀ i, ‖(planeChartRatios C θ q).2 i‖ ≤ B) := by
  let δ := min (1/D^2) (1/2)
  let R := max (D^2) Z
  have pos := zero_lt_one.trans_le balanced
  have inv : 0 < 1/D := by positivity
  have margin : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨r,B,rp,bounds⟩ := planeUniformAnalyticRatios θ R δ ((sq_nonneg _).trans (le_max_left ..)) margin
  refine ⟨r,B,rp,?_⟩
  intro A rank
  obtain ⟨s,C,_,ident,coeff,recover⟩ := planeIncidenceCoordinateChart A rank θ
  refine ⟨s,C,ident,coeff,?_⟩
  intro U V p a image zBound t
  obtain ⟨x,hx⟩ := image
  obtain ⟨scale,inc⟩ := p.incidence
  let b := V.mulVec (integralDirection p.right)
  have live (i) : a i≠0 := norm_pos_iff.mp (inv.trans_le (p.leftBalance.conjugate i).1)
  have b0 : b 0≠0 := norm_pos_iff.mp (inv.trans_le (p.rightBalance.conjugate 0).1)
  have den : 1-θ 0*(p.z : ℂ)≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le p.rootDenominator)
  have eqns := recover x b (p.z : ℂ) scale
  dsimp only at eqns
  rw [hx] at eqns
  obtain ⟨forms,exactRatios⟩ := eqns live b0 den inc
  have size (i) : 1/D^2 ≤ ‖a i/a (s 0)‖ ∧ ‖a i/a (s 0)‖ ≤ D^2 := by
    rw [norm_div]
    constructor
    · calc
        _ = (1/D)/D := by ring
        _ ≤ _ := div_le_div₀ (norm_nonneg _) (p.leftBalance.conjugate i).1
          (inv.trans_le (p.leftBalance.conjugate _).1) (p.leftBalance.conjugate _).2
    · calc
        _ ≤ D/(1/D) := div_le_div₀ pos.le (p.leftBalance.conjugate i).2 inv (p.leftBalance.conjugate _).1
        _ = _ := by simp [div_eq_mul_inv,sq]
  have center : ‖t‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg ((sq_nonneg _).trans (le_max_left ..))).mpr
    intro j
    fin_cases j
    · exact (size _).2.trans (le_max_left ..)
    · exact (size _).2.trans (le_max_left ..)
    · simpa [t] using zBound.trans (le_max_right (D^2) Z)
  refine ⟨forms,exactRatios,bounds C t coeff center (fun i => ?_) ((min_le_right ..).trans p.rootDenominator)⟩
  rw [show planeChartLinear C t i = _ from forms i]
  exact (min_le_left ..).trans (size i).1

end
end SquareFreeQuintic
