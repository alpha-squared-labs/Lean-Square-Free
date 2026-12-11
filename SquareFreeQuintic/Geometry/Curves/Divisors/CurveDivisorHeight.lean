/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveSampledDivisor
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PatchBounds

/-! A single power of X bounds the integer throughout the prime window. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset OAI.QuarticPowerFree
noncomputable section

private theorem parameterHeight_le (E C X P : ℝ) (e : 0≤E) (c : 0≤C) (one : 1≤X)
    (ec : E*C≤X) (lo : X≤P) (hi : P≤X^(5/2:ℝ)) : curveParameterHeight E C X P≤X^2 := by
  have xp := zero_le_one.trans one
  have root : P^(1/5:ℝ)≤X := calc
    _ ≤ (X^(5/2:ℝ))^(1/5:ℝ) := Real.rpow_le_rpow (xp.trans lo) hi (by norm_num)
    _ = X^((5/2:ℝ)*(1/5)) := (Real.rpow_mul xp ..).symm
    _ ≤ X^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = X := Real.rpow_one _
  have ratio := Real.rpow_le_one_of_one_le_of_nonpos (one.trans lo) (by norm_num : (-2/5:ℝ)≤0)
  have scale (w : ℝ) (h : w≤X) : E*(C*w)≤X^2 := by
    rw [←mul_assoc,pow_two]
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg e c)).trans (mul_le_mul_of_nonneg_right ec xp)
  exact max_le (one_le_pow₀ one) (max_le (scale _ root) (scale _ (mul_le_of_le_one_right xp ratio)))

/-- With any fixed exponent for the row height, both interpolation
blocks and the common resultant are bounded by a uniform power of X. -/
theorem curveDivisorPolynomialHeight (D w : ℕ) (C₀ : ℤ) :
    ∃ u : ℕ, ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,0≤H → H≤X^w → ∀ a b : ℕ,a≤D → b≤D →
      let height (d : ℕ) := integralKernelHeight (5*(d+1)) (2*H^(d+1))
      curveDivisorHeightBound a b H C₀≤X^u ∧ max (height a) (height b)≤X^u := by
  let N := 5*(D+1)
  let k := w*(D+1)+1
  let h := 2*k*(N+1)+1
  let j := (h+1)*(D+D)+1
  let cutoff (d : Fin (D+1)) : ℝ := max (kernelHeightConstant (5*(d.val+1)))
    (max ((d.val+d.val).factorial:ℝ) (5*(1+4*(d.val:ℝ))^4))
  refine ⟨max (1+j*2+j) h,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), 
    eventually_ge_atTop |(C₀:ℝ)|, eventually_ge_atTop (univ.sup' univ_nonempty cutoff)] with X two con menu H hp size a b ha hb
  have one : 1≤X := by linarith
  have xp := zero_le_one.trans one
  have threshold (d : ℕ) (hd : d≤D) := (le_sup' cutoff (mem_univ (⟨d,by omega⟩ : Fin (D+1)))).trans menu
  let height (d : ℕ) := integralKernelHeight (5*(d+1)) (2*H^(d+1))
  have height_pos (d) : 0≤height d := by unfold height integralKernelHeight; positivity
  have height_le (d : ℕ) (hd : d≤D) : height d≤X^h := by
    let n := 5*(d+1)
    have arg : 2*H^(d+1)≤X^k := calc
      _ ≤ X * (X^w)^(D+1) := by
        apply mul_le_mul two _ (by positivity) xp
        exact (pow_le_pow_left₀ hp size _).trans (pow_le_pow_right₀ (one_le_pow₀ one) (by omega))
      _ = _ := by rw [←pow_mul,pow_succ]; ring
    have nn : n≤N := by dsimp [n,N]; omega
    have ker : integralKernelHeight n (2*H^(d+1)) ≤ integralKernelHeight n (X^k) := by
      unfold integralKernelHeight
      gcongr
    calc
      _ ≤ _ := ker
      _ ≤ _ := kernel_height_pow_bound n k X one
      _ ≤ X*X^(2*k*(N+1)) := by
        apply mul_le_mul ((le_max_left ..).trans (threshold d hd)) _ (by positivity) xp
        exact pow_le_pow_right₀ one (Nat.mul_le_mul_left _ (by omega))
      _ = X^h := by rw [show h=2*k*(N+1)+1 from rfl,pow_succ]; ring
  let B₀ := max (height a) (height b)
  have bp : 0≤B₀ := (height_pos a).trans (le_max_left ..)
  have bs : B₀≤X^h := max_le (height_le a ha) (height_le b hb)
  let bound (d : ℕ) := ((d+d).factorial:ℝ)*(5*(1+4*(d:ℝ))^4*B₀)^(d+d)
  have bound_pos (d) : 0≤bound d := by dsimp [bound]; positivity
  have bound_le (d : ℕ) (hd : d≤D) : bound d≤X^j := by
    have facts : max ((d+d).factorial:ℝ) (5*(1+4*(d:ℝ))^4)≤X := (le_max_right ..).trans (threshold d hd)
    have inner : 5*(1+4*(d:ℝ))^4*B₀ ≤ X^(h+1) := by
      rw [pow_succ X h,mul_comm (X^h)]
      exact mul_le_mul ((le_max_right ..).trans facts) bs bp xp
    calc
      _ ≤ X*(X^(h+1))^(D+D) := by
        apply mul_le_mul ((le_max_left ..).trans facts) _ (by positivity) xp
        exact (pow_le_pow_left₀ (by positivity) inner _).trans (pow_le_pow_right₀ (one_le_pow₀ one) (by omega))
      _ = _ := by rw [←pow_mul,show j=(h+1)*(D+D)+1 from rfl,pow_succ]; ring
  refine ⟨?_,bs.trans (pow_le_pow_right₀ one (le_max_right ..))⟩
  apply le_trans _ (pow_le_pow_right₀ one (le_max_left (1+j*2+j) h))
  change |(C₀:ℝ)| *(bound a)^2*bound b≤_
  calc
    _ ≤ X*(X^j)^2*X^j := by gcongr <;> first | exact bound_le _ ha | exact bound_le _ hb
    _ = _ := by simp only [pow_add,pow_one,pow_mul]

/-- The exponent and the scale threshold precede both mixed degrees, the
prime segment, the interpolation samples and the resultant witnesses. -/
theorem curveDivisorHeightEstimates (D : ℕ) (E C : ℝ) (e : 0≤E) (c : 0≤C) (C₀ : ℤ) :
    ∃ u : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ a b : ℕ, a≤D → b≤D →
        let H := curveParameterHeight E C X P
        let height (d : ℕ) := integralKernelHeight (5*(d+1)) (2*H^(d+1))
        curveDivisorHeightBound a b H C₀≤X^u ∧ max (height a) (height b)≤X^u ∧ H≤X^2 := by
  obtain ⟨u,hu⟩ := curveDivisorPolynomialHeight D 2 C₀
  refine ⟨u,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (E*C)] with X bound one ec P lo hi a b ha hb
  have size := parameterHeight_le E C X P e c one ec lo hi
  have both := bound _ (zero_le_one.trans (le_max_left ..)) size a b ha hb
  exact ⟨both.1,both.2,size⟩

/-- The common height of the primitive conic rows is at most X¹³
on the full prime window, uniformly before the choice of the conic. -/
theorem curveConicWindowHeight (E C : ℝ) (e : 0≤E) (c : 0≤C) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) → 36*(curveParameterHeight E C X P)^6≤X^13 := by
  filter_upwards [eventually_ge_atTop (36:ℝ),eventually_ge_atTop (E*C)] with X large ec P lo hi
  have size := parameterHeight_le E C X P e c (by linarith) ec lo hi
  calc
    _ ≤ X*(X^2)^6 := mul_le_mul large (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) size _) (by positivity) (by linarith)
    _ = _ := by ring

/-- The same uniform height estimate projected to the common integer. -/
theorem curveDivisorHeightPower (D : ℕ) (E C : ℝ) (e : 0≤E) (c : 0≤C) (C₀ : ℤ) :
    ∃ u : ℕ, ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ a b : ℕ, a≤D → b≤D → curveDivisorHeightBound a b (curveParameterHeight E C X P) C₀≤X^u := by
  obtain ⟨u,hu⟩ := curveDivisorHeightEstimates D E C e c C₀
  exact ⟨u,hu.mono fun _ bound P lo hi a b ha hb => (bound P lo hi a b ha hb).1⟩

end
end SquareFreeQuintic
