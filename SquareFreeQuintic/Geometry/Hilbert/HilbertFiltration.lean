/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Branches.BranchGeometry
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The normalized boundary filtration sums and their Hilbert limits. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- Average normalized order of the factor L₀ of bidegree (2,1). -/
def filtrationMean (V : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..min (1/2) t, V (1-2*u) (t-u)) / V 1 t

open Finset in
theorem mixedVolume_homogeneous (r : ℕ) (d : ℕ → ℕ) (c A B : ℝ) :
    mixedVolume r d (c*A) (c*B) = c^r * mixedVolume r d A B := by
  unfold mixedVolume
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hc : c^r = c^(r-i) * c^i := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [mul_pow, mul_pow, hc]
  ring

private theorem finiteBiMonomials {K : Type*} [CommSemiring K] {h : ℕ} (a b : Fin h → K) (l s : ℕ) :
    (biMonomialValues a b l s).Finite := by
  let vals (z : (Fin h → Fin (l+1)) × (Fin h → Fin (s+1))) :=
    ∏ i, a i ^ (z.1 i).val * b i ^ (z.2 i).val
  apply (Set.finite_range vals).subset
  rintro _ ⟨I,J,hI,hJ,rfl⟩
  have bound (L : Fin h → ℕ) (i : Fin h) : L i ≤ ∑ j, L j :=
    Finset.single_le_sum_of_canonicallyOrdered (f := L) (Finset.mem_univ i)
  exact ⟨(fun i => ⟨I i,by have := bound I i; omega⟩,
    fun i => ⟨J i,by have := bound J i; omega⟩),rfl⟩

/-- Multiplying by powers of two nonzero axis coordinates embeds each
bidegree in every larger bidegree, including on subprojections. -/
theorem biHilbertMonoOfAxis {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ}
    (a b : Fin h → K) (o : Fin h) (ha : a o ≠ 0) (hb : b o ≠ 0)
    {l s l' s' : ℕ} (hl : l ≤ l') (hs : s ≤ s') :
    biHilbert a b l s ≤ biHilbert a b l' s' := by
  let U := Submodule.span ℂ (Set.range a)
  let V := Submodule.span ℂ (Set.range b)
  let z := (a o)^(l'-l)*(b o)^(s'-s)
  let f := LinearMap.mulLeft ℂ z
  have nz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have mem : z ∈ U^(l'-l)*V^(s'-s) := Submodule.mul_mem_mul
    (U.pow_mem_pow (Submodule.subset_span ⟨o,rfl⟩) _) (V.pow_mem_pow (Submodule.subset_span ⟨o,rfl⟩) _)
  have : Module.Finite ℂ (Submodule.span ℂ (biMonomialValues a b l' s')) := Module.Finite.of_fg (Submodule.fg_span (finiteBiMonomials a b l' s'))
  unfold biHilbert
  rw [(Submodule.equivMapOfInjective f (mul_right_injective₀ nz) _).finrank_eq]
  apply Submodule.finrank_mono
  rintro _ ⟨u,hu,rfl⟩
  rw [biMonomialSpanPowers] at hu ⊢
  have eqn : U^(l'-l)*V^(s'-s)*(U^l*V^s) = U^l'*V^s' := by
    rw [mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel hl,Nat.sub_add_cancel hs]
  exact eqn ▸ Submodule.mul_mem_mul mem hu

theorem branchBiHilbertMono {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {l s l' s' : ℕ} (hl : l ≤ l') (hs : s ≤ s') :
    biHilbert D.a D.b l s ≤ biHilbert D.a D.b l' s' :=
  biHilbertMonoOfAxis D.a D.b 0 (D.unitCoords 0).1 (D.unitCoords 0).2 hl hs

private theorem mixedVolume_continuous (r : ℕ) (d : ℕ → ℕ) :
    Continuous (fun p : ℝ × ℝ => mixedVolume r d p.1 p.2) := by
  unfold mixedVolume
  fun_prop

private theorem floorRate (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m : ℕ => (⌊c*m⌋₊ : ℝ) / m) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

/-- Ray estimates for a sequence of possibly different Hilbert functions.
The sampling degree on each fixed positive integral ray may tend to
infinity independently of the index selecting the branch. -/
def MovingHilbertRays (r : ℕ) (V : ℝ → ℝ → ℝ) (H : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    Tendsto (fun m => (r.factorial : ℝ)*H m (a*k m) (b*k m)/(k m : ℝ)^r) atTop (𝓝 (V a b))

private theorem sampledHilbertRay {r : ℕ} {V : ℝ → ℝ → ℝ} {H : ℕ → ℕ → ℕ → ℕ}
    (hm : MovingHilbertRays r V H) (hom : ∀ c a b, V (c*a) (c*b) = c^r*V a b)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (r.factorial : ℝ) * H m (a*⌊c*m⌋₊) (b*⌊c*m⌋₊) / (m:ℝ)^r)
      atTop (𝓝 (V (c*a) (c*b))) := by
  have ht := tendsto_nat_floor_mul_atTop c hc
  rw [hom,mul_comm]
  apply ((hm a b ha hb _ ht).mul ((floorRate c hc.le).pow r)).congr'
  filter_upwards [ht.eventually_gt_atTop 0,eventually_gt_atTop 0] with m hq hm'
  have hq' : (⌊c*m⌋₊ : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

/-- Squeezing between positive rational rays also works when the branch
varies at every index. Monotonicity is needed only within a single branch. -/
theorem movingHilbertBidegrees {r : ℕ} {V : ℝ → ℝ → ℝ} {H : ℕ → ℕ → ℕ → ℕ}
    (hm : MovingHilbertRays r V H) (mono : ∀ m {a b a' b'}, a ≤ a' → b ≤ b' → H m a b ≤ H m a' b')
    (cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2)) (hom : ∀ c a b, V (c*a) (c*b) = c^r*V a b)
    (L S : ℕ → ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hL : Tendsto (fun m => (L m : ℝ)/m) atTop (𝓝 x)) (hS : Tendsto (fun m => (S m : ℝ)/m) atTop (𝓝 y)) :
    Tendsto (fun m : ℕ => (r.factorial : ℝ)*H m (L m) (S m)/(m:ℝ)^r) atTop (𝓝 (V x y)) := by
  have compare (P Q : ℕ → ℕ) (u v : ℝ)
      (p : Tendsto (fun m => (P m : ℝ)/m) atTop (𝓝 u))
      (q : Tendsto (fun m => (Q m : ℝ)/m) atTop (𝓝 v)) (lt : u < v) :
      ∀ᶠ m in atTop, P m ≤ Q m := by
    filter_upwards [p.eventually_lt q lt,eventually_gt_atTop 0] with m h pos
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp h).le
  have weight (m a b a' b' : ℕ) (h₁ : a ≤ a') (h₂ : b ≤ b') :
      (r.factorial : ℝ)*H m a b/(m:ℝ)^r ≤
        (r.factorial : ℝ)*H m a' b'/(m:ℝ)^r := by
    gcongr
    exact mono m h₁ h₂
  have rate (a : ℕ) (c : ℝ) (hc : 0 < c) :
      Tendsto (fun m : ℕ => ((a*⌊c*m⌋₊ : ℕ) : ℝ)/m) atTop (𝓝 (c*a)) := by
    simpa only [Nat.cast_mul,mul_div_assoc,mul_comm c] using (floorRate c hc.le).const_mul (a:ℝ)
  let lo (u : ℝ) (j : ℕ) := ⌊u*j⌋₊
  let hi (u : ℝ) (j : ℕ) := ⌈u*j⌉₊+1
  have lo_lim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹ * lo u j) atTop (𝓝 u) := by
    have hj : Tendsto (fun j : ℕ => (j:ℝ)/((j:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
    have hh := (floorRate u hu.le).mul hj
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with j pos
    dsimp [lo]
    field_simp
  have hi_lim (u : ℝ) (hu : 0 < u) :
      Tendsto (fun j : ℕ => (j:ℝ)⁻¹ * hi u j) atTop (𝓝 u) := by
    have hh := ((tendsto_nat_ceil_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at hh
    apply hh.congr
    intro j
    simp only [Function.comp_apply,hi,Nat.cast_add,Nat.cast_one,div_eq_mul_inv]
    ring
  apply tendsto_order.mpr
  constructor
  · intro t ht
    have v := cont.continuousAt.tendsto.comp ((lo_lim x hx).prodMk_nhds (lo_lim y hy))
    obtain ⟨j,good,pa,pb⟩ := ((v.eventually (lt_mem_nhds ht)).and
      (((tendsto_nat_floor_mul_atTop x hx).eventually_gt_atTop 0).and
       ((tendsto_nat_floor_mul_atTop y hy).eventually_gt_atTop 0))).exists
    let c := ((j:ℝ)+1)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have strict (u : ℝ) (hu : 0 < u) : c * lo u j < u := by
      rw [show c*lo u j = (lo u j : ℝ)/((j:ℝ)+1) by dsimp [c]; ring]
      apply (div_lt_iff₀ (by positivity)).mpr
      have h := Nat.floor_le (mul_nonneg hu.le (Nat.cast_nonneg j))
      dsimp [lo]; linarith
    filter_upwards [(sampledHilbertRay hm hom _ _ pa pb c hc).eventually (lt_mem_nhds good),
      compare _ L _ _ (rate (lo x j) c hc) hL (strict x hx),
      compare _ S _ _ (rate (lo y j) c hc) hS (strict y hy)] with m hg h₁ h₂
    exact hg.trans_le (weight m _ _ _ _ h₁ h₂)
  · intro t ht
    have v := cont.continuousAt.tendsto.comp ((hi_lim x hx).prodMk_nhds (hi_lim y hy))
    obtain ⟨j,good,pos⟩ := ((v.eventually (gt_mem_nhds ht)).and (eventually_gt_atTop 0)).exists
    let c := (j:ℝ)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have strict (u : ℝ) : u < c * hi u j := by
      rw [show c*hi u j = (hi u j : ℝ)/(j:ℝ) by dsimp [c]; ring]
      apply (lt_div_iff₀ (by positivity)).mpr
      simp only [hi,Nat.cast_add,Nat.cast_one]
      linarith [Nat.le_ceil (u*j)]
    filter_upwards [(sampledHilbertRay hm hom (hi x j) (hi y j) (by simp [hi]) (by simp [hi]) c hc).eventually (gt_mem_nhds good),
      compare L _ _ _ hL (rate (hi x j) c hc) (strict x),
      compare S _ _ _ hS (rate (hi y j) c hc) (strict y)] with m hg h₁ h₂
    exact (weight m _ _ _ _ h₁ h₂).trans_lt hg

/-- Specialization of moving-bidegree convergence to a fixed branch. -/
theorem mixedDegreesMovingLimit {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} {d : ℕ → ℕ} (hm : MixedDegrees D r d) (L S : ℕ → ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hL : Tendsto (fun m => (L m : ℝ)/m) atTop (𝓝 x))
    (hS : Tendsto (fun m => (S m : ℝ)/m) atTop (𝓝 y)) :
    Tendsto (fun m : ℕ => (r.factorial : ℝ) * biHilbert D.a D.b (L m) (S m) / (m:ℝ)^r)
      atTop (𝓝 (mixedVolume r d x y)) := by
  apply movingHilbertBidegrees (H := fun _ => biHilbert D.a D.b) _ (fun _ {_ _ _ _} h₁ h₂ => branchBiHilbertMono D h₁ h₂)
    (mixedVolume_continuous r d) (mixedVolume_homogeneous r d) L S hx hy hL hS
  intro a b ha hb k hk
  exact (hm a b ha hb).comp hk

private def hilbertStep (M : ℝ) (L : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  let k := ⌈u*M⌉₊
  if k ∈ Finset.Icc 1 L then w k else 0

/-- Each complete filtration layer contributes an interval of length 1/M.
The last, possibly fractional, cell is assigned weight zero. -/
private theorem integralHilbertStep {M T : ℝ} {L : ℕ} (w : ℕ → ℝ)
    (hM : 0 < M) (hT : 0 ≤ T) (hL : (L:ℝ) ≤ T*M) :
    (∫ u in (0:ℝ)..T, hilbertStep M L w u) = (∑ k ∈ Finset.Icc 1 L, w k) / M := by
  classical
  let cell (k : ℕ) := Set.Ioc (((k-1:ℕ):ℝ)/M) ((k:ℝ)/M)
  have mem (k : ℕ) (hk : k ≠ 0) (u : ℝ) : u ∈ cell k ↔ ⌈u*M⌉₊ = k := by
    rw [Nat.ceil_eq_iff hk]
    exact and_congr (div_lt_iff₀ hM) (le_div_iff₀ hM)
  have cells (u : ℝ) : hilbertStep M L w u =
      ∑ k ∈ Finset.Icc 1 L, (cell k).indicator (fun _ => w k) u := by
    unfold hilbertStep
    by_cases live : ⌈u*M⌉₊ ∈ Finset.Icc 1 L
    · simp only [live, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem _ live]
      · exact (Set.indicator_of_mem ((mem ⌈u*M⌉₊ (by have := Finset.mem_Icc.mp live; omega) u).mpr rfl) (fun _ => w ⌈u*M⌉₊)).symm
      · intro j hj ne
        exact Set.indicator_of_notMem (fun hu => ne ((mem j (by have := Finset.mem_Icc.mp hj; omega) u).mp hu).symm) _
    · simp only [live, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      apply Set.indicator_of_notMem
      intro hu
      apply live
      rwa [(mem k (by have := Finset.mem_Icc.mp hk; omega) u).mp hu]
  rw [intervalIntegral.integral_of_le hT]
  simp_rw [cells]
  rw [integral_finsetSum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro k hk
    have ⟨one,top⟩ := Finset.mem_Icc.mp hk
    have inc : cell k ⊆ Set.Ioc 0 T :=
      Set.Ioc_subset_Ioc (by positivity) ((div_le_iff₀ hM).mpr ((Nat.cast_le.mpr top).trans hL))
    rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_right.mpr inc,setIntegral_const,
      Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hM.le),
      Nat.cast_sub one,Nat.cast_one,smul_eq_mul]
    ring
  · intro k _
    exact (integrable_const (w k)).indicator measurableSet_Ioc

/-- The filtration sum for moving branches with uniform ray
estimates, including rounding and the possible terminal axis. -/
theorem movingFiltrationMean {r : ℕ} {V : ℝ → ℝ → ℝ} {H : ℕ → ℕ → ℕ → ℕ}
    (hm : MovingHilbertRays r V H) (mono : ∀ m {a b a' b'}, a ≤ a' → b ≤ b' → H m a b ≤ H m a' b')
    (cont : Continuous (fun p : ℝ × ℝ => V p.1 p.2)) (hom : ∀ c a b, V (c*a) (c*b) = c^r*V a b)
    (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hV : 0 < V A B) :
    Tendsto (fun m : ℕ =>
      (∑ k ∈ Finset.Icc 1 (min (m*A/2) (m*B)), (H m (m*A-2*k) (m*B-k) : ℝ)) /
      ((m*A : ℕ) * (H m (m*A) (m*B) : ℝ))) atTop (𝓝 (filtrationMean V ((B : ℝ)/A))) := by
  classical
  let T := min (1/2:ℝ) ((B:ℝ)/A)
  let M (m : ℕ) : ℝ := m*A
  let last (m : ℕ) := min (m*A/2) (m*B)
  let w (m k : ℕ) := (H m (m*A-2*k) (m*B-k):ℝ)/(H m (m*A) (m*B):ℝ)
  have aPos : 0 < (A:ℝ) := by positivity
  have tPos : 0 < T := lt_min (by norm_num) (by positivity)
  have mass (m : ℕ) : (last m:ℝ) ≤ T*M m := by
    rw [show T*M m = min ((m:ℝ)*A/2) (m*B) by
      dsimp [T,M]; rw [min_mul_of_nonneg _ _ (by positivity)]; congr 1 <;> field_simp]
    refine le_min ?_ ?_
    · apply (le_div_iff₀ (by norm_num)).mpr
      have le : last m * 2 ≤ m*A := (Nat.mul_le_mul_right 2 (min_le_left ..)).trans (Nat.div_mul_le_self ..)
      exact_mod_cast le
    · exact_mod_cast min_le_right (m*A/2) (m*B)
  have unit (m k : ℕ) : 0 ≤ w m k ∧ w m k ≤ 1 := by
    have bound : (H m (m*A-2*k) (m*B-k):ℝ) ≤ (H m (m*A) (m*B):ℝ) := by
      exact_mod_cast mono m (Nat.sub_le (m*A) (2*k)) (Nat.sub_le (m*B) k)
    exact ⟨by dsimp [w]; positivity,div_le_one_of_le₀ bound (by positivity)⟩
  let step := fun m => hilbertStep (M m) (last m) (w m)
  let f := fun u : ℝ => V (1-2*u) ((B:ℝ)/A-u) / V 1 ((B:ℝ)/A)
  have pointwise (u : ℝ) (hu : 0 < u) (ht : u < T) :
      Tendsto (fun m => step m u) atTop (𝓝 (f u)) := by
    let k (m : ℕ) := ⌈u*M m⌉₊
    have kLim : Tendsto (fun m : ℕ => (k m:ℝ)/m) atTop (𝓝 (u*A)) := by
      simpa only [Function.comp_def,k,M,mul_left_comm,mul_assoc,mul_comm] using
        (tendsto_nat_ceil_mul_div_atTop (mul_nonneg hu.le aPos.le)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu₁ := ht.trans_le (min_le_left _ _)
    have hu₂ := ht.trans_le (min_le_right _ _)
    have xPos : 0 < (A:ℝ)-2*(u*A) := by nlinarith [mul_pos (sub_pos.mpr hu₁) aPos]
    have yPos : 0 < (B:ℝ)-u*A := sub_pos.mpr ((lt_div_iff₀ aPos).mp hu₂)
    have live : ∀ᶠ m : ℕ in atTop, k m ∈ Finset.Icc 1 (last m) := by
      have ha := (kLim.const_mul 2).eventually (gt_mem_nhds (show 2*(u*A) < A by linarith))
      have hb := kLim.eventually (gt_mem_nhds (show u*A < B by linarith))
      filter_upwards [ha,hb,eventually_gt_atTop 0] with m ha hb pos
      have mp : 0 < (m:ℝ) := by positivity
      change 2*((k m:ℝ)/m) < A at ha
      rw [← mul_div_assoc,div_lt_iff₀ mp,mul_comm (A:ℝ)] at ha
      have la : 2*k m ≤ m*A := by exact_mod_cast ha.le
      have lb : k m ≤ m*B := by
        exact_mod_cast ((div_lt_iff₀ mp).mp hb).le.trans_eq (mul_comm (B:ℝ) m)
      refine Finset.mem_Icc.mpr ⟨?_,le_min ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega)) lb⟩
      have kp : 0 < k m := Nat.ceil_pos.mpr (by dsimp [M]; positivity)
      omega
    have lLim : Tendsto (fun m => ((m*A-2*k m : ℕ):ℝ)/m) atTop (𝓝 ((A:ℝ)-2*(u*A))) := by
      apply (tendsto_const_nhds.sub (kLim.const_mul 2)).congr'
      filter_upwards [live,eventually_gt_atTop 0] with m h pos
      have hle : 2*k m ≤ m*A := by
        have := (Finset.mem_Icc.mp h).2.trans (min_le_left ..); omega
      simp only [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    have sLim : Tendsto (fun m => ((m*B-k m : ℕ):ℝ)/m) atTop (𝓝 ((B:ℝ)-u*A)) := by
      apply (tendsto_const_nhds.sub kLim).congr'
      filter_upwards [live,eventually_gt_atTop 0] with m h pos
      have hle : k m ≤ m*B := (Finset.mem_Icc.mp h).2.trans (min_le_right ..)
      simp only [Nat.cast_sub hle,Nat.cast_mul]
      field_simp
    have num := movingHilbertBidegrees hm mono cont hom _ _ xPos yPos lLim sLim
    have den := hm A B hA hB id tendsto_id
    have ratio := num.div den hV.ne'
    have volumeRatio : V ((A:ℝ)-2*(u*A)) ((B:ℝ)-u*A) / V A B = f u := by
      have hn : (A:ℝ)-2*(u*A) = A*(1-2*u) := by ring
      have hb : (B:ℝ)-u*A = A*((B:ℝ)/A-u) := by field_simp
      have hd : V A B = A^r * V 1 ((B:ℝ)/A) := by
        convert hom (A:ℝ) 1 ((B:ℝ)/A) using 2 <;> field_simp
      rw [hn,hb,hom,hd]
      exact mul_div_mul_left _ _ (pow_ne_zero r aPos.ne')
    rw [volumeRatio] at ratio
    apply ratio.congr'
    filter_upwards [live,eventually_gt_atTop 0] with m h pos
    dsimp only [Pi.div_apply,Function.comp_apply,step,hilbertStep,w,id_eq]
    rw [ite_eq_left h,Nat.mul_comm A m,Nat.mul_comm B m,div_div_div_cancel_right₀ (by positivity)]
    exact mul_div_mul_left _ _ (by positivity)
  have limit : Tendsto (fun m => ∫ u in (0:ℝ)..T, step m u) atTop (𝓝 (∫ u in (0:ℝ)..T, f u)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · apply Eventually.of_forall
      intro m
      let val (k : ℕ) := if k ∈ Finset.Icc 1 (last m) then w m k else 0
      exact ((measurable_of_countable val).comp ((measurable_id.mul_const (M m)).nat_ceil)).aestronglyMeasurable
    · exact .of_forall fun m => .of_forall fun u _ => by
        dsimp only [step,hilbertStep]
        split_ifs
        · rw [Real.norm_of_nonneg (unit m _).1]; exact (unit m _).2
        · simp
    · exact intervalIntegrable_const
    · filter_upwards [(volume : Measure ℝ).ae_ne T] with u ne hu
      rw [Set.uIoc_of_le tPos.le] at hu
      exact pointwise u hu.1 (lt_of_le_of_ne hu.2 ne)
  have value : (∫ u in (0:ℝ)..T, f u) = filtrationMean (V) ((B:ℝ)/A) :=
    intervalIntegral.integral_div _ _
  rw [value] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop 0] with m pos
  rw [show (∫ u in (0:ℝ)..T, step m u) = _ from integralHilbertStep (w m) (by dsimp [M]; positivity) tPos.le (mass m)]
  simp only [w,← Finset.sum_div,last,M,Nat.cast_mul]
  ring

/-- Convergence of the normalized filtration sum along a positive integral ray on a fixed branch. -/
theorem filtrationMeanLimit {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (d : ℕ → ℕ) (hm : MixedDegrees D r d) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hV : 0 < mixedVolume r d A B) :
    Tendsto (fun m : ℕ =>
      (∑ k ∈ Finset.Icc 1 (min (m*A/2) (m*B)),
        (biHilbert D.a D.b (m*A-2*k) (m*B-k) : ℝ)) /
      ((m*A : ℕ) * (biHilbert D.a D.b (m*A) (m*B) : ℝ))) atTop
      (nhds (filtrationMean (mixedVolume r d) ((B : ℝ)/A))) := by
  apply movingFiltrationMean (H := fun _ => biHilbert D.a D.b) _ (fun _ {_ _ _ _} h₁ h₂ => branchBiHilbertMono D h₁ h₂)
    (mixedVolume_continuous r d) (mixedVolume_homogeneous r d) A B hA hB hV
  intro a b ha hb k hk
  exact (hm a b ha hb).comp hk

/-- On an actual branch of transcendence degree r, using the
same mixed degrees for every positive rational slope. -/
theorem branchFiltrationMeanLimit {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (rank : Algebra.trdeg ℂ K = r) :
    ∃ d, MixedDegrees D r d ∧ ∀ A B : ℕ, 0 < A → 0 < B →
      Tendsto (fun m : ℕ =>
        (∑ k ∈ Finset.Icc 1 (min (m*A/2) (m*B)),
          (biHilbert D.a D.b (m*A-2*k) (m*B-k) : ℝ)) /
        ((m*A : ℕ) * (biHilbert D.a D.b (m*A) (m*B) : ℝ))) atTop
        (𝓝 (filtrationMean (mixedVolume r d) ((B:ℝ)/A))) := by
  obtain ⟨d,hm,pos⟩ := existsMixedDegrees D rank
  exact ⟨d,hm,fun A B ha hb =>
    filtrationMeanLimit D d hm A B ha hb (mixedVolume_pos pos (by positivity) (by positivity))⟩

end
end SquareFreeQuintic
