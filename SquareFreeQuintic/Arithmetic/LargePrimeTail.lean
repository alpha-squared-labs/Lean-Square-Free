/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SquareFreeQuintic.Arithmetic.NumberFields.NumberField
import SquareFreeQuintic.Counting.Windows.LowMiddleWindowCount
import SquareFreeQuintic.Counting.Windows.LaterWindowCount

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The six uniform single-segment estimates. -/
structure QuinticSegmentEstimates (F : IntPoly) : Prop where
  low : WindowBound F 1 1.2501 0.9998
  middle : WindowBound F 1.2501 1.485 0.99992
  leftCenter : WindowBound F 1.485 1.500 0.99993
  rightCenter : WindowBound F 1.500 (5/3) 0.99990
  right : WindowBound F (5/3) 2.10 0.9985
  farTail : CofactorBound F 2.10

/-- Three tail bounds for pair counts above fixed prime cutoffs, extending the segment bounds. -/
structure QuinticTailEstimates (F : IntPoly) : Prop extends QuinticSegmentEstimates F where
  total : TailBound F aboveScale 0.99997
  from127 : TailBound F (fromPower (127/80)) 0.99895
  from176 : TailBound F (fromPower 1.76) 0.98

open Filter Polynomial in
/-- Beyond the integer roots, a prime square divisor is bounded by the value height. -/
theorem polynomialPrimeSupport (F : IntPoly) (hne : F ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ divisionPairs F X (fun _ => True), (u.2 : ℝ) ≤ C * X^((F.natDegree : ℝ)/2) := by
  let H := F.map (Int.castRingHom ℝ)
  have hdeg : H.degree ≤ (X^(F.natDegree) : ℝ[X]).degree := by
    rw [degree_X_pow, ← degree_eq_natDegree hne]
    exact degree_map_le
  obtain ⟨c,hc,hpoly⟩ := (H.isBigO_atTop_of_degree_le _ hdeg).exists_pos
  obtain ⟨B,hB⟩ := eventually_atTop.mp hpoly.bound
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_atTop_not_isRoot hne)
  refine ⟨Real.sqrt (c*2^F.natDegree), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (N : ℝ), eventually_gt_atTop 0]
    with t ht hN' ht0
  intro ⟨n,p⟩ ⟨hn,hn',hp,_,hdiv⟩
  have hnonzero : F.eval (n : ℤ) ≠ 0 := hN _ (by exact_mod_cast hN'.trans hn.le)
  have hbound := hB (n : ℝ) (ht.trans hn.le)
  have hval : H.eval (n : ℝ) = ((F.eval (n : ℤ) : ℤ) : ℝ) := by
    simp [H, eval_map]
  rw [Real.norm_eq_abs, hval, Real.norm_eq_abs, eval_pow, eval_X, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) _)] at hbound
  have hle : (p : ℤ)^2 ≤ |F.eval (n : ℤ)| := Int.le_of_dvd (abs_pos.mpr hnonzero) ((dvd_abs _ _).mpr hdiv)
  have hreal : (p : ℝ)^2 ≤ |((F.eval (n : ℤ) : ℤ) : ℝ)| := by exact_mod_cast hle
  have hp2 := hreal.trans (hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' _) hc.le))
  rw [mul_pow, ← mul_assoc] at hp2
  have hs := Real.sqrt_le_sqrt hp2
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (t ^ F.natDegree),
    ← Real.rpow_natCast_mul ht0.le] at hs
  simpa [div_eq_mul_inv] using hs

section
open Finset Filter

def primeWindow (lo hi X : ℝ) (p : ℕ) : Prop := X^lo ≤ (p:ℝ) ∧ (p:ℝ) ≤ X^hi

theorem boundedPrimePairs (F : IntPoly) (X U : ℝ) (s : ℕ → Prop) (hs : ∀ p, s p → (p:ℝ) ≤ U) :
    (divisionPairs F X s).Finite := by
  refine ((Iic ⌊2*X⌋₊).finite_toSet.prod (Iic ⌊U⌋₊).finite_toSet).subset ?_
  rintro ⟨n,p⟩ ⟨_,hn,_,hp,_⟩
  exact ⟨mem_Iic.mpr (Nat.le_floor hn), mem_Iic.mpr (Nat.le_floor (hs p hp))⟩

/-- Restart at X^lo and retain just the pairs belonging to this window at its last segment. -/
theorem sumPrimeWindow (F : IntPoly) {lo hi e a : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hea : e < a)
    (hwin : WindowBound F lo hi e) : TailBound F (primeWindow lo hi) a := by
  classical
  obtain ⟨C,hC,h⟩ := hwin
  let A := hi / Real.log 2
  have hA : 0 ≤ A := div_nonneg hhi (Real.log_pos (by norm_num)).le
  refine ⟨(A+1)*C, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr hea)).bound zero_lt_one
  filter_upwards [h,hlog,eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hw hl hx hlogX
  have hx' := zero_lt_one.trans hx
  have logpos := Real.log_pos hx
  simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_pos logpos, abs_of_pos (Real.rpow_pos_of_pos hx' _), one_mul] at hl
  let L := X^lo
  let P (j : ℕ) := (2:ℝ)^j * L
  let N := ⌊A*Real.log X⌋₊+1
  let js := (range N).filter (fun j => P j ≤ X^hi)
  let pairs (j : ℕ) := divisionPairs F X fun p => P j ≤ (p:ℝ) ∧ (p:ℝ) < 2*P j
  let blocks (j : ℕ) := (boundedPrimePairs F X (2*P j) _ (fun _ h => h.2.le) : (pairs j).Finite).toFinset
  have cover : divisionPairs F X (primeWindow lo hi X) ⊆ (js.biUnion blocks : Finset (ℕ × ℕ)) := by
    rintro ⟨n,p⟩ ⟨hn,hn',hp,⟨hpL,hpU⟩,hd⟩
    have hL : 1 ≤ L := Real.one_le_rpow hx.le hlo
    have hLp : 0 < L := zero_lt_one.trans_le hL
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hLp).mpr hpL) (by norm_num : (1:ℝ)<2)
    have hP : P j ≤ p := (le_div_iff₀ hLp).mp hj
    have hpP : (p:ℝ) < 2 * P j := by
      have v := (div_lt_iff₀ hLp).mp hj'
      calc
        _ < (2:ℝ)^(j+1) * L := v
        _ = _ := by dsimp [P]; rw [pow_succ]; ring
    have hjU : (2:ℝ)^j ≤ X^hi := (le_mul_of_one_le_right (by positivity) hL).trans (hP.trans hpU)
    have hreal := Real.log_le_log (by positivity) hjU
    rw [Real.log_pow, Real.log_rpow hx'] at hreal
    have hindex : j ≤ ⌊A*Real.log X⌋₊ := by
      apply Nat.le_floor
      dsimp [A]
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact hreal
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hindex), hP.trans hpU⟩,
      by simpa only [blocks, Set.Finite.mem_toFinset] using (show (n,p) ∈ pairs j from ⟨hn,hn',hp,⟨hP,hpP⟩,hd⟩)⟩
  have hcard : (js.card : ℝ) ≤ (A+1)*Real.log X := by
    have hn : (N:ℝ) ≤ A*Real.log X+1 := by
      dsimp [N]; push_cast; linarith [Nat.floor_le (mul_nonneg hA logpos.le)]
    have hj : js.card ≤ N := (card_filter_le ..).trans_eq (card_range N)
    exact ((Nat.cast_le (α := ℝ)).mpr hj).trans (hn.trans (by linarith))
  refine ⟨(boundedPrimePairs F X (X^hi) _ (fun _ h => h.2)), ?_⟩
  have hc := (Set.ncard_le_ncard cover).trans_eq (Set.ncard_coe_finset _)
  have hr := (Nat.cast_le (α := ℝ)).mpr (hc.trans card_biUnion_le)
  rw [Nat.cast_sum] at hr
  calc
    _ ≤ _ := hr
    _ ≤ ∑ _ ∈ js, C*X^e := by
      apply sum_le_sum
      intro j hj
      have hB : (blocks j).card = (pairs j).ncard := (Set.ncard_eq_toFinset_card _ _).symm
      rw [hB]
      exact hw (P j) (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx' _).le (one_le_pow₀ (by norm_num))) (mem_filter.mp hj).2
    _ = (js.card : ℝ)*(C*X^e) := by simp
    _ ≤ ((A+1)*X^(a-e))*(C*X^e) := by gcongr; exact hcard.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    _ = _ := by rw [show ((A+1)*X^(a-e))*(C*X^e) = ((A+1)*C)*(X^(a-e)*X^e) by ring, ← Real.rpow_add hx', sub_add_cancel]

theorem joinPrimeWindows (F : IntPoly) {l m r a : ℝ} (hl : TailBound F (primeWindow l m) a)
    (hr : TailBound F (primeWindow m r) a) : TailBound F (primeWindow l r) a := by
  obtain ⟨A,hA,ha⟩ := hl
  obtain ⟨B,hB,hb⟩ := hr
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with X h₁ h₂
  have hsub : divisionPairs F X (primeWindow l r X) ⊆
      divisionPairs F X (primeWindow l m X) ∪ divisionPairs F X (primeWindow m r X) := by
    rintro ⟨n,p⟩ ⟨hn,hn',hp,⟨hlo,hhi⟩,hd⟩
    rcases le_total (p:ℝ) (X^m) with h | h
    · exact Or.inl ⟨hn,hn',hp,⟨hlo,h⟩,hd⟩
    · exact Or.inr ⟨hn,hn',hp,⟨h,hhi⟩,hd⟩
  have hfin := h₁.1.union h₂.1
  refine ⟨hfin.subset hsub,?_⟩
  have hc := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)
  rw [add_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr hc).trans (by push_cast; exact add_le_add h₁.2 h₂.2)
theorem extendWindowAtSupport (F : IntPoly) {lo hi a : ℝ} (cut : ℝ → ℕ → Prop)
    (hlo : ∀ᶠ X : ℝ in atTop, ∀ p, cut X p → X^lo ≤ (p:ℝ))
    (hhi : ∀ᶠ X : ℝ in atTop, ∀ u ∈ divisionPairs F X (fun _ => True), (u.2:ℝ) ≤ X^hi)
    (hwin : TailBound F (primeWindow lo hi) a) : TailBound F cut a := by
  obtain ⟨C,hC,h⟩ := hwin
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hlo,hhi] with X hb hl hr
  have sub : divisionPairs F X (cut X) ⊆ divisionPairs F X (primeWindow lo hi X) := by
    rintro ⟨n,p⟩ ⟨hn,hn',hp,hc,hd⟩
    exact ⟨hn,hn',hp,⟨hl p hc,hr (n,p) ⟨hn,hn',hp,trivial,hd⟩⟩,hd⟩
  exact ⟨hb.1.subset sub, ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard sub hb.1)).trans hb.2⟩

theorem farCofactorWindow (F : IntPoly) (h : CofactorBound F 2.10) : WindowBound F 2.10 3 0.8 := by
  obtain ⟨C,hC,hfar⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hfar,eventually_gt_atTop (1:ℝ)] with X hf hX
  intro P hp _
  have hx := zero_lt_one.trans hX
  have hpos := Real.rpow_pos_of_pos hx (2.10:ℝ)
  have hdiv : X^5/P^2 ≤ X^(0.8:ℝ) := calc
    _ ≤ X^5/(X^(2.10:ℝ))^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hp 2)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast X 5, ← Real.rpow_sub hx]
      norm_num
  exact (hf P hp).trans (by
    have hone := Real.one_le_rpow hX.le (by norm_num : (0:ℝ) ≤ 0.8)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hone hdiv) hC.le])

end

variable (F : IntPoly) (hF : IrreducibleQuintic F)
include hF

/-- The uniform segment bound with exponent `0.9998` for `X ≤ P ≤ X^1.2501`. -/
theorem lowWindow : WindowBound F 1 1.2501 0.9998 := lowWindowBound F hF

/-- The uniform segment bound with exponent `0.99992` for `X^1.2501 ≤ P ≤ X^1.485`. -/
theorem middleWindow : WindowBound F 1.2501 1.485 0.99992 := middleWindowBound F hF

/-- The two central segment bounds and the stronger one for `X^(127/80) ≤ P ≤ X^(5/3)`. -/
theorem centralWindows :
    WindowBound F 1.485 1.500 0.99993 ∧ WindowBound F 1.500 (5/3) 0.99990 ∧
    WindowBound F (127/80) (5/3) 0.99888 := centralWindowBounds F hF
/-- The restricted window starting at `X^1.76` has segment exponent `0.97976`. -/
theorem rightWindows :
    WindowBound F (5/3) 2.10 0.9985 ∧ WindowBound F 1.76 2.10 0.97976 :=
  rightWindowBounds F hF

/-- The nonzero values of the irreducible quintic bound the support in p. -/
theorem quinticPrimeSupport :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∀ u ∈ divisionPairs F X (fun _ => True), (u.2 : ℝ) ≤ C * X^(5/2 : ℝ) := by
  have hne : F ≠ 0 := fun h => by simpa [h] using hF.1
  simpa [hF.1] using polynomialPrimeSupport F hne

open Filter in
/-- Sum dyadic segments starting at each cutoff. The two stronger
tail bounds use sharper estimates on their initial windows. -/
theorem sumQuinticWindows (segments : QuinticSegmentEstimates F)
    (from127 : WindowBound F (127/80) (5/3) 0.99888)
    (from176 : WindowBound F 1.76 2.10 0.97976) :
    TailBound F aboveScale 0.99997 ∧ TailBound F (fromPower (127/80)) 0.99895 ∧
    TailBound F (fromPower 1.76) 0.98 := by
  obtain ⟨C,_,hs⟩ := quinticPrimeSupport F hF
  have support : ∀ᶠ X : ℝ in atTop, ∀ u ∈ divisionPairs F X (fun _ => True), (u.2:ℝ) ≤ X^(3:ℝ) := by
    filter_upwards [hs,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop C,
      eventually_gt_atTop (0:ℝ)] with X hX hc hx
    intro u hu
    calc
      _ ≤ C * X^(5/2:ℝ) := hX u hu
      _ ≤ X^(1/2:ℝ) * X^(5/2:ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have far {a : ℝ} (ha : 0.8 < a) := sumPrimeWindow F (by norm_num) (by norm_num) ha (farCofactorWindow F segments.farTail)
  have right {a : ℝ} (ha : 0.9985 < a) := joinPrimeWindows F
    (sumPrimeWindow F (by norm_num) (by norm_num) ha segments.right) (far (by linarith : 0.8 < a))
  refine ⟨extendWindowAtSupport F (lo := 1) _ (.of_forall (fun X p h => by simpa using (le_of_lt h : X ≤ (p:ℝ)))) support ?_,
    extendWindowAtSupport F _ (.of_forall (fun _ _ h => h)) support ?_,
    extendWindowAtSupport F _ (.of_forall (fun _ _ h => h)) support ?_⟩
  · apply joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) segments.low)
    apply joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) segments.middle)
    apply joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) segments.leftCenter)
    exact joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) segments.rightCenter) (right (by norm_num))
  · exact joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) from127) (right (by norm_num))
  · exact joinPrimeWindows F (sumPrimeWindow F (by norm_num) (by norm_num) (by norm_num) from176) (far (by norm_num))

/-- The six segment and three tail bounds for a fixed irreducible quintic. -/
theorem quintic_large_prime_tail : QuinticTailEstimates F := by
  obtain ⟨left,right,late⟩ := centralWindows F hF
  obtain ⟨outer,last⟩ := rightWindows F hF
  obtain ⟨C,hC,hfar⟩ := fixedCofactorSegment F hF
  have hfar' : CofactorBound F 2.10 := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hfar, Filter.eventually_ge_atTop (1:ℝ)] with X h X1
    intro P hp
    exact h P ((Real.rpow_le_rpow_of_exponent_le X1 (by norm_num : (1:ℝ) ≤ 2.10)).trans hp)
  let seg : QuinticSegmentEstimates F := ⟨lowWindow F hF, middleWindow F hF, left, right, outer, hfar'⟩
  obtain ⟨h₁,h₂,h₃⟩ := sumQuinticWindows F hF seg late last
  exact ⟨seg,h₁,h₂,h₃⟩

end
end SquareFreeQuintic
