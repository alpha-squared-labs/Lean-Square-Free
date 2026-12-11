/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.PairedGrid
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Metric
open scoped Topology NNReal
noncomputable section

private theorem lipschitzOnCompactChart {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {S : Set E}
    (compact : IsCompact S) (f : E → F) (smooth : ∀ x ∈ S, ContDiffAt ℂ 1 f x) :
    ∃ L, LipschitzOnWith L f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
  intro x hx
  obtain ⟨L,U,hU,hL⟩ := (smooth x hx).exists_lipschitzOnWith
  exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

/-- Coordinate ratios in the chosen chart, after a linear change of coordinates. -/
def directionRatios (A : Matrix (Fin 5) (Fin 5) ℂ) (x : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  (A.mulVec x i)/(A.mulVec x 0)

theorem directionRatiosLipschitz (A : Matrix (Fin 5) (Fin 5) ℂ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ≥0, ∀ x y : Fin 5 → ℂ, ‖x‖ ≤ R → δ ≤ ‖A.mulVec x 0‖ →
      ‖y‖ ≤ R → δ ≤ ‖A.mulVec y 0‖ →
      dist (directionRatios A x) (directionRatios A y) ≤ L * dist x y := by
  let S := closedBall (0 : Fin 5 → ℂ) R ∩ {x | δ ≤ ‖A.mulVec x 0‖}
  have compact : IsCompact S := (isCompact_closedBall ..).inter_right (isClosed_le continuous_const (by
    dsimp [Matrix.mulVec,dotProduct]; fun_prop))
  obtain ⟨L,hL⟩ := lipschitzOnCompactChart compact (directionRatios A) (by
    intro x hx
    have ne : A.mulVec x 0 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hx.2)
    apply contDiffAt_pi.mpr
    intro i
    exact (show ContDiffAt ℂ 1 (fun v => A.mulVec v i) x by dsimp [Matrix.mulVec,dotProduct]; fun_prop).div
      (by dsimp [Matrix.mulVec,dotProduct]; fun_prop) ne)
  exact ⟨L,fun x y hx dx hy dy => hL.dist_le_mul x ⟨by simpa using hx,dx⟩ y ⟨by simpa using hy,dy⟩⟩

/-- The omitted coordinate is reinserted as one after dividing by the chosen
maximal integral-basis coordinate. Reordering the basis fixes its index at zero. -/
def integralDirection (x : Fin 4 → ℝ) : Fin 5 → ℂ := Fin.cons 1 (fun i => (x i : ℂ))

private theorem integralDirection_dist (x y : Fin 4 → ℝ) :
    dist (integralDirection x) (integralDirection y) = dist x y := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    intro i
    refine Fin.cases (by simp [integralDirection]) (fun i => ?_) i
    simpa [integralDirection,Complex.isometry_ofReal.dist_eq] using dist_le_pi_dist x y i
  · apply (dist_pi_le_iff dist_nonneg).2
    intro i
    simpa [integralDirection,Complex.isometry_ofReal.dist_eq] using dist_le_pi_dist (integralDirection x) (integralDirection y) i.succ

private theorem inverseDirectionRatios (A : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit A.det)
    (x : Fin 5 → ℂ) (hx : x 0 = 1) (h : A.mulVec x 0 ≠ 0) :
    A⁻¹.mulVec (directionRatios A x) = (A.mulVec x 0)⁻¹ • x ∧
    directionRatios A⁻¹ (directionRatios A x) = x := by
  have repr : directionRatios A x = (A.mulVec x 0)⁻¹ • A.mulVec x := by
    ext i; simp [directionRatios, div_eq_inv_mul]
  have inv : A⁻¹.mulVec (directionRatios A x) = (A.mulVec x 0)⁻¹ • x := by
    rw [repr,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]
  refine ⟨inv,?_⟩
  funext i
  simp [directionRatios,inv,hx]
  field_simp

/-- After division by the zeroth conjugates, incidence
gives u_i² v_i = (1 - θ_i z)/(1 - θ₀ z). Solving
for v uses k = 2, and solving for u² uses k = 1. -/
def conjugatePartner (θ : Fin 5 → ℂ) (k : ℕ) (p : (Fin 5 → ℂ) × ℂ) (i : Fin 5) : ℂ :=
  ((1-θ i*p.2)/(1-θ 0*p.2))/(p.1 i)^k

theorem conjugatePartnerLipschitz (θ : Fin 5 → ℂ) (k : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ≥0, ∀ p q : (Fin 5 → ℂ) × ℂ,
      ‖p‖ ≤ R → δ ≤ ‖1-θ 0*p.2‖ → (∀ i, δ ≤ ‖p.1 i‖) →
      ‖q‖ ≤ R → δ ≤ ‖1-θ 0*q.2‖ → (∀ i, δ ≤ ‖q.1 i‖) →
      dist (conjugatePartner θ k p) (conjugatePartner θ k q) ≤ L * dist p q := by
  let S := closedBall (0 : (Fin 5 → ℂ) × ℂ) R ∩
    {p | δ ≤ ‖1-θ 0*p.2‖ ∧ ∀ i, δ ≤ ‖p.1 i‖}
  have closed : IsClosed {p : (Fin 5 → ℂ) × ℂ | ∀ i, δ ≤ ‖p.1 i‖} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have denomClosed : IsClosed {p : (Fin 5 → ℂ) × ℂ | δ ≤ ‖1-θ 0*p.2‖} :=
    isClosed_le continuous_const (by fun_prop)
  have compact : IsCompact S := (isCompact_closedBall ..).inter_right (denomClosed.inter closed)
  obtain ⟨L,hL⟩ := lipschitzOnCompactChart compact (conjugatePartner θ k) (by
    intro p hp
    have denom : 1-θ 0*p.2 ≠ 0 := norm_pos_iff.mp (hδ.trans_le hp.2.1)
    apply contDiffAt_pi.mpr
    intro i
    have ne : p.1 i ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hδ.trans_le (hp.2.2 i)))
    dsimp [conjugatePartner]
    fun_prop (disch := assumption))
  exact ⟨L,fun p q hp dp ap hq dq aq =>
    hL.dist_le_mul p ⟨by simpa using hp,dp,ap⟩ q ⟨by simpa using hq,dq,aq⟩⟩

/-- A fixed sign for each real and imaginary part separates the two square
roots within the patch, including points on a coordinate axis. -/
def directionQuadrant (z : ℂ) : Bool × Bool := (decide (0 ≤ z.re), decide (0 ≤ z.im))

theorem quadrantSquareDistance (x y : ℂ) (same : directionQuadrant x = directionQuadrant y) :
    ‖x‖ * dist x y ≤ dist (x^2) (y^2) := by
  have sign {a b : ℝ} (h : decide (0 ≤ a) = decide (0 ≤ b)) : 0 ≤ a*b := by
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := by simpa [ha] using h.symm
      exact mul_nonneg ha hb
    · have hb : ¬ 0 ≤ b := by simpa [ha] using h.symm
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge hb)
  have hr := sign (congrArg Prod.fst same)
  have hi := sign (congrArg Prod.snd same)
  have le : ‖x‖ ≤ ‖x+y‖ := by
    have sum := Complex.sq_norm (x+y)
    have own := Complex.sq_norm x
    simp [Complex.normSq_apply] at sum own
    nlinarith [sq_nonneg y.re,sq_nonneg y.im,norm_nonneg x,norm_nonneg (x+y)]
  rw [dist_eq_norm,dist_eq_norm, sq_sub_sq, norm_mul]
  gcongr

/-- On a maximal integral-basis chart the affine coordinates have absolute
value at most one. Balance compares all five conjugates to the chosen axis. -/
structure BalancedDirection (A : Matrix (Fin 5) (Fin 5) ℂ) (C : ℝ) (x : Fin 4 → ℝ) : Prop where
  axis : ∀ i, |x i| ≤ 1
  conjugate : ∀ i, 1/C ≤ ‖A.mulVec (integralDirection x) i‖ ∧
    ‖A.mulVec (integralDirection x) i‖ ≤ C

theorem balancedRatioBounds {A : Matrix (Fin 5) (Fin 5) ℂ} {C : ℝ} (hC : 1 ≤ C)
    {x : Fin 4 → ℝ} (hx : BalancedDirection A C x) (i : Fin 5) :
    1/C^2 ≤ ‖directionRatios A (integralDirection x) i‖ ∧
    ‖directionRatios A (integralDirection x) i‖ ≤ C^2 := by
  have pos := zero_lt_one.trans_le hC
  have inv : 0 < 1/C := by positivity
  rw [directionRatios,norm_div]
  constructor
  · calc
      1/C^2 = (1/C)/C := by ring
      _ ≤ _ := div_le_div₀ (norm_nonneg _) (hx.conjugate i).1 (inv.trans_le (hx.conjugate 0).1) (hx.conjugate 0).2
  · calc
      _ ≤ C/(1/C) := div_le_div₀ pos.le (hx.conjugate i).2 inv (hx.conjugate 0).1
      _ = C^2 := by simp [div_eq_mul_inv,sq]

private theorem integralDirection_norm {x : Fin 4 → ℝ} (bound : ∀ i, |x i| ≤ 1) :
    ‖integralDirection x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  refine Fin.cases (by simp [integralDirection]) (fun j => ?_) i
  simpa [integralDirection,Real.norm_eq_abs] using bound j

/-- The normalized conjugates and the four integral-basis directions control
one another on the entire balanced chart, with one constant per matrix. -/
theorem balancedDirectionDistances (A : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit A.det)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : Fin 4 → ℝ, BalancedDirection A C x → BalancedDirection A C y →
      let u := directionRatios A (integralDirection x)
      let v := directionRatios A (integralDirection y)
      dist u v ≤ L * dist x y ∧ dist x y ≤ L * dist u v := by
  have pos := zero_lt_one.trans_le hC
  have inv : 0 < 1/C := by positivity
  obtain ⟨D,forward⟩ := directionRatiosLipschitz A 1 (1/C) inv
  obtain ⟨E,back⟩ := directionRatiosLipschitz A⁻¹ (C^2) (1/C) inv
  let L : ℝ := max 1 (max D E : ℝ)
  refine ⟨L,le_max_left ..,?_⟩
  intro x y hx hy u v
  have init {s : Fin 4 → ℝ} (hs : BalancedDirection A C s) :
      let a := directionRatios A (integralDirection s)
      ‖a‖ ≤ C^2 ∧ 1/C ≤ ‖A⁻¹.mulVec a 0‖ ∧ directionRatios A⁻¹ a = integralDirection s := by
    intro a
    have dpos := inv.trans_le (hs.conjugate 0).1
    obtain ⟨w,eqn⟩ := inverseDirectionRatios A unit (integralDirection s) rfl (norm_pos_iff.mp dpos)
    refine ⟨(pi_norm_le_iff_of_nonneg (sq_nonneg C)).2 (fun i => (balancedRatioBounds hC hs i).2),?_,eqn⟩
    change 1/C ≤ ‖A⁻¹.mulVec (directionRatios A (integralDirection s)) 0‖
    rw [w]
    simpa [integralDirection,one_div] using (one_div_le_one_div_of_le dpos (hs.conjugate 0).2)
  obtain ⟨ux,dx,rx⟩ := init hx
  obtain ⟨uy,dy,ry⟩ := init hy
  have f := forward _ _ (integralDirection_norm hx.axis) (hx.conjugate 0).1
    (integralDirection_norm hy.axis) (hy.conjugate 0).1
  rw [integralDirection_dist] at f
  have g := back _ _ ux dx uy dy
  rw [rx,ry,integralDirection_dist] at g
  exact ⟨f.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) dist_nonneg),
    g.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) dist_nonneg)⟩

/-- Taking ratios at index zero eliminates the common
nonzero scale of the normalized integral axes. -/
theorem directionIncidenceRatios {a b θ : Fin 5 → ℂ} {scale z : ℂ}
    (a0 : a 0 ≠ 0) (b0 : b 0 ≠ 0) (den : 1-θ 0*z ≠ 0)
    (eqn : ∀ i, a i ^ 2 * b i = scale * (1-θ i*z)) (i : Fin 5) :
    (a i/a 0)^2 * (b i/b 0) = (1-θ i*z)/(1-θ 0*z) := by
  rw [div_pow,div_mul_div_comm,div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 a0) b0) den,eqn i,eqn 0]
  ring

theorem scaledCellDistance {M : ℕ} (hp : 0 < M) (x y : Fin 4 → ℝ)
    (same : directionGridCell M x = directionGridCell M y) : dist x y ≤ 1/M := by
  have pos : 0 < (M : ℝ) := by exact_mod_cast hp
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have eqn := congrFun same i
  change ⌊(M:ℝ)*x i⌋ = ⌊(M:ℝ)*y i⌋ at eqn
  have lo := Int.floor_le ((M:ℝ)*x i)
  have hi := Int.lt_floor_add_one ((M:ℝ)*x i)
  rw [eqn] at lo hi
  have lo' := Int.floor_le ((M:ℝ)*y i)
  have hi' := Int.lt_floor_add_one ((M:ℝ)*y i)
  rw [Real.dist_eq,abs_le,← neg_div]
  exact ⟨(div_le_iff₀ pos).2 (by linarith),(le_div_iff₀ pos).2 (by linarith)⟩

/-- A point in two fixed maximal-axis charts. The factor common to
all five equations absorbs the two axis scales and the integer n. -/
structure PairedDirectionPoint (A B : Matrix (Fin 5) (Fin 5) ℂ) (θ : Fin 5 → ℂ) (C : ℝ) where
  left : Fin 4 → ℝ
  right : Fin 4 → ℝ
  z : ℝ
  leftBalance : BalancedDirection A C left
  rightBalance : BalancedDirection B C right
  rootDenominator : 1/2 ≤ ‖1-θ 0*(z : ℂ)‖
  incidence : ∃ scale : ℂ, ∀ i,
    (A.mulVec (integralDirection left) i)^2 * B.mulVec (integralDirection right) i =
      scale * (1-θ i*(z : ℂ))

private theorem partnerEquations {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C : ℝ}
    (hC : 1 ≤ C) (p : PairedDirectionPoint A B θ C) :
    let u := directionRatios A (integralDirection p.left)
    let v := directionRatios B (integralDirection p.right)
    conjugatePartner θ 2 (u,p.z) = v ∧ conjugatePartner θ 1 (v,p.z) = fun i => u i ^ 2 := by
  intro u v
  obtain ⟨scale,hs⟩ := p.incidence
  have inv : 0 < 1/C := by positivity
  have den : 1-θ 0*(p.z : ℂ) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le p.rootDenominator)
  have prod (i : Fin 5) : (u i)^2*(v i) = (1-θ i*(p.z : ℂ))/(1-θ 0*(p.z : ℂ)) :=
    directionIncidenceRatios (norm_pos_iff.mp (inv.trans_le (p.leftBalance.conjugate 0).1))
      (norm_pos_iff.mp (inv.trans_le (p.rightBalance.conjugate 0).1)) den hs i
  have pos : 0 < 1/C^2 := by positivity
  constructor
  · funext i
    exact (div_eq_iff (pow_ne_zero 2 (norm_pos_iff.mp (pos.trans_le (balancedRatioBounds hC p.leftBalance i).1)))).2
      ((prod i).symm.trans (mul_comm ..))
  · funext i
    simp only [conjugatePartner,pow_one]
    exact (div_eq_iff (norm_pos_iff.mp (pos.trans_le (balancedRatioBounds hC p.rightBalance i).1))).2
      (prod i).symm

private theorem squareInverseDistance {C : ℝ} (hC : 0 < C) (u v : Fin 5 → ℂ)
    (lower : ∀ i, 1/C ≤ ‖u i‖) (color : ∀ i, directionQuadrant (u i) = directionQuadrant (v i)) :
    dist u v ≤ C * dist (fun i => u i^2) (fun i => v i^2) := by
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have h := (mul_le_mul_of_nonneg_right (lower i) dist_nonneg).trans (quadrantSquareDistance _ _ (color i))
  have hd := h.trans (dist_le_pi_dist (fun i => u i^2) (fun i => v i^2) i)
  rwa [one_div,← div_eq_inv_mul, div_le_iff₀ hC,mul_comm _ C] at hd

/-- Forward and reverse partner oscillation, uniform in the scale
and sample. In the reverse direction fix the quadrants of the
five normalized conjugates. There are at most 4^5 such choices. -/
theorem incidenceGridPartners (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (θ : Fin 5 → ℂ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (p : ι → PairedDirectionPoint A B θ C)
      (M : ℕ), 0 < M → (∀ a ∈ s, 0 ≤ (p a).z ∧ (p a).z ≤ 1/M) →
      (∀ a ∈ s, ∀ b ∈ s, ∀ i, directionQuadrant (directionRatios A (integralDirection (p a).left) i) =
        directionQuadrant (directionRatios A (integralDirection (p b).left) i)) →
      gridPartnerDiameter M K s (fun a => (p a).left) (fun a => (p a).right) ∧
      gridPartnerDiameter M K s (fun a => (p a).right) (fun a => (p a).left) := by
  obtain ⟨L,hl,leftDist⟩ := balancedDirectionDistances A hA C hC
  obtain ⟨H,hh,rightDist⟩ := balancedDirectionDistances B hB C hC
  let R := C^2
  let δ := min (1/R) (1/2)
  have hR : 1 ≤ R := one_le_pow₀ hC
  have dp : 0 < δ := by dsimp [δ,R]; positivity
  obtain ⟨D,forward⟩ := conjugatePartnerLipschitz θ 2 R δ dp
  obtain ⟨E,back⟩ := conjugatePartnerLipschitz θ 1 R δ dp
  let K := ⌈max (H*(D*L)) (L*(R*(E*H)))⌉₊
  refine ⟨K,?_⟩
  intro ι s p M hM hz color
  have pos : 0 < (M : ℝ) := by exact_mod_cast hM
  let r : ℝ := 1/M
  have rr : 0 ≤ r := by dsimp [r]; positivity
  have r1 : r ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hM)
  let u a := directionRatios A (integralDirection (p a).left)
  let v a := directionRatios B (integralDirection (p a).right)
  have domain {G : Matrix (Fin 5) (Fin 5) ℂ} {x : Fin 4 → ℝ}
      (bal : BalancedDirection G C x) (a : ι) (ha : a ∈ s) :
      let t := directionRatios G (integralDirection x)
      ‖(t, ((p a).z : ℂ))‖ ≤ R ∧ δ ≤ ‖1-θ 0*((p a).z : ℂ)‖ ∧ ∀ i, δ ≤ ‖t i‖ := by
    intro t
    have bd := hz a ha
    refine ⟨max_le ((pi_norm_le_iff_of_nonneg (sq_nonneg C)).2 (fun i => (balancedRatioBounds hC bal i).2)) ?_,
      (min_le_right ..).trans (p a).rootDenominator,fun i => (min_le_left ..).trans (balancedRatioBounds hC bal i).1⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg bd.1] using bd.2.trans (r1.trans hR)
  have zdist (a b : ι) (ha : a ∈ s) (hb : b ∈ s) : dist ((p a).z : ℂ) ((p b).z : ℂ) ≤ r := by
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_le]
    obtain ⟨al,au⟩ := hz a ha
    obtain ⟨bl,bu⟩ := hz b hb
    dsimp [r]; constructor <;> linarith
  have scale {x y : Fin 4 → ℝ} {F : ℝ} (fK : F ≤ K) (d : dist x y ≤ F*r) (i : Fin 4) :
      |(M : ℝ)*(x i-y i)| ≤ K := by
    rw [abs_mul,abs_of_pos pos]
    have hi := (dist_le_pi_dist x y i).trans d
    rw [Real.dist_eq] at hi
    calc
      _ ≤ (M : ℝ)*(F*r) := by gcongr
      _ = F := by dsimp [r]; field_simp
      _ ≤ _ := fK
  have kbound : max (H*(D*L)) (L*(R*(E*H))) ≤ (K : ℝ) := Nat.le_ceil _
  constructor
  · intro a ha b hb same i
    have dx := scaledCellDistance hM _ _ same
    have lu := (leftDist _ _ (p a).leftBalance (p b).leftBalance).1
    obtain ⟨pa,da,ua⟩ := domain (p a).leftBalance a ha
    obtain ⟨pb,db,ub⟩ := domain (p b).leftBalance b hb
    have f := forward _ _ pa da ua pb db ub
    rw [(partnerEquations hC _).1,(partnerEquations hC _).1] at f
    have du : dist (u a,((p a).z : ℂ)) (u b,((p b).z : ℂ)) ≤ L*r :=
      max_le (lu.trans (by gcongr)) ((zdist a b ha hb).trans (le_mul_of_one_le_left rr hl))
    apply scale ((le_max_left ..).trans kbound) _ i
    calc
      _ ≤ H*dist (v a) (v b) := (rightDist _ _ (p a).rightBalance (p b).rightBalance).2
      _ ≤ H*((D:ℝ)*(L*r)) := by gcongr; exact f.trans (by gcongr)
      _ = _ := by ring
  · intro a ha b hb same i
    have dy := scaledCellDistance hM _ _ same
    have lv := (rightDist _ _ (p a).rightBalance (p b).rightBalance).1
    obtain ⟨pa,da,va⟩ := domain (p a).rightBalance a ha
    obtain ⟨pb,db,vb⟩ := domain (p b).rightBalance b hb
    have f := back _ _ pa da va pb db vb
    rw [(partnerEquations hC _).2,(partnerEquations hC _).2] at f
    have dv : dist (v a,((p a).z : ℂ)) (v b,((p b).z : ℂ)) ≤ H*r :=
      max_le (lv.trans (by gcongr)) ((zdist a b ha hb).trans (le_mul_of_one_le_left rr hh))
    have sqdist := squareInverseDistance (zero_lt_one.trans_le hR) (u a) (u b)
      (fun i => (balancedRatioBounds hC (p a).leftBalance i).1) (color a ha b hb)
    apply scale ((le_max_right ..).trans kbound) _ i
    calc
      _ ≤ L*dist (u a) (u b) := (leftDist _ _ (p a).leftBalance (p b).leftBalance).2
      _ ≤ L*(R*((E:ℝ)*(H*r))) := by gcongr; exact sqdist.trans (by gcongr; exact f.trans (by gcongr))
      _ = _ := by ring

end
end SquareFreeQuintic
