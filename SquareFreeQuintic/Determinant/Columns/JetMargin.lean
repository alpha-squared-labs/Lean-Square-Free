/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetCutoffs

@[expose] public section
namespace SquareFreeQuintic
open Filter
noncomputable section
open scoped Topology

/-- With the actual Hilbert length, filtration mean and local divisibility
weight, a strict limiting threshold selects a fixed finite section degree.
The savings here are exactly the ones from the finite jet cutoffs,
including their linear error. The parameter g is the archimedean term. -/
theorem jetCuttingMargin (r : ℕ) (hr : 0 < r) (V g h ξ γ ρ W : ℝ) (hV : 0 < V) (hg : 0 < g)
    (A : ℕ → ℝ) (length : ℕ → ℕ) (mean : ℕ → ℝ) (large : Tendsto A atTop atTop)
    (volume : Tendsto (fun m => (r.factorial : ℝ)*(length m : ℝ)/(A m)^r) atTop (𝓝 V))
    (filtered : Tendsto mean atTop (𝓝 γ))
    (strict : (1+1/(r:ℝ))*(h-ξ*γ)/V^(1/(r:ℝ))-g < ρ) :
    let q := 1/(r:ℝ)
    let c := 1/((r.factorial:ℝ)*g^r)
    ∀ᶠ m : ℕ in atTop, let L := (length m : ℝ)
      L*A m*(h-ξ*mean m) - ((c⁻¹)^q*L^(q+1)/(q+1)-L*(W+2)) <
      ρ*(monomialWeight r (length m) : ℝ) := by
  intro q c
  let f := (r.factorial : ℝ)
  let root := fun m => (f*(length m : ℝ))^q
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < q := one_div_pos.mpr hr'
  have fpos : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have denom : 0 < q+1 := by linarith
  have frac : (r:ℝ)/(r+1) = 1/(q+1) := by dsimp [q]; field_simp; ring
  have actual (x : ℝ) (hx : 0 < x) : (x^r)^q = x := by
    rw [← Real.rpow_natCast_mul hx.le]; dsimp [q]; simp [hr'.ne']
  have lim : Tendsto (fun m => root m/A m) atTop (𝓝 (V^q)) := by
    apply ((Real.continuousAt_rpow_const _ _ (Or.inr hq.le)).tendsto.comp volume).congr'
    filter_upwards [large.eventually_gt_atTop 0] with m hm
    dsimp [root,Function.comp_def]
    rw [Real.div_rpow (mul_nonneg fpos.le (Nat.cast_nonneg _)) (pow_nonneg hm.le _),actual _ hm]
  obtain ⟨C,localError⟩ := monomialWeightEstimate r hr
  let extra := W+2+|ρ| * C
  have inverse : Tendsto (fun m => (A m)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp large
  have margin := ((((lim.const_mul (ρ+g)).div_const (q+1)).sub
    ((tendsto_const_nhds (x := h)).sub (filtered.const_mul ξ))).sub (inverse.const_mul extra))
  have positive : 0 < (ρ+g)*V^q/(q+1)-(h-ξ*γ)-extra*0 := by
    change (1+q)*(h-ξ*γ)/V^q-g < ρ at strict
    have vx := Real.rpow_pos_of_pos hV q
    have step := (div_lt_iff₀ vx).mp (show (1+q)*(h-ξ*γ)/V^q < ρ+g by linarith)
    rw [mul_zero,sub_zero,sub_pos,lt_div_iff₀ denom]
    linarith
  filter_upwards [margin.eventually (lt_mem_nhds positive),large.eventually_gt_atTop 0,
    volume.eventually (lt_mem_nhds hV)] with m gap ha spatial
  let L := (length m : ℝ)
  have hl : 0 < L := by
    by_contra! z
    have zz : (length m : ℝ) = 0 := le_antisymm z (Nat.cast_nonneg _)
    simp [zz] at spatial
  have normalized : L*(A m*(h-ξ*mean m) + extra) < L*((ρ+g)*root m/(q+1)) := by
    change 0 < (ρ+g)*(root m/A m)/(q+1)-(h-ξ*mean m)-extra*(A m)⁻¹ at gap
    apply mul_lt_mul_of_pos_left _ hl
    field_simp [ha.ne',denom.ne'] at gap ⊢
    nlinarith only [gap]
  have expand : L^(q+1) = L^q*L := Real.rpow_add_one hl.ne' _
  have quot : (c⁻¹)^q = f^q*g := by
    dsimp [c,f]
    rw [one_div,inv_inv,Real.mul_rpow fpos.le (pow_nonneg hg.le _),actual _ hg]
  have raw := localError (length m)
  change |(monomialWeight r (length m) : ℝ) - (r:ℝ)/(r+1)*f^q*L^(1+q)| ≤ C*L at raw
  have rwmain : (r:ℝ)/(r+1)*f^q*L^(1+q) = L*root m/(q+1) := by
    change _ = L*(f*L)^q/(q+1)
    rw [frac,add_comm 1 q,expand,Real.mul_rpow fpos.le hl.le]; ring
  rw [rwmain] at raw
  have scaled := neg_le_abs (ρ*((monomialWeight r (length m):ℝ)-L*root m/(q+1)))
  rw [abs_mul] at scaled
  have lower := scaled.trans (mul_le_mul_of_nonneg_left raw (abs_nonneg ρ))
  change L*A m*(h-ξ*mean m) - ((c⁻¹)^q*L^(q+1)/(q+1)-L*(W+2)) < _
  rw [quot,expand]
  have prod : root m = f^q*L^q := Real.mul_rpow fpos.le hl.le
  rw [prod] at normalized lower
  dsimp only [extra] at normalized
  field_simp [denom.ne'] at normalized lower ⊢
  nlinarith only [mul_lt_mul_of_pos_left normalized hl,lower]

/-- The whole paired threshold is divided by k^(1/r). Each copy has
the same real saving and may cost an extra fixed height per
column, while the integral divisibility uses all k·L columns. -/
theorem pairedMultiplicityMargin (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (V g h ξ γ ρ W overhead : ℝ) (hV : 0 < V) (hg : 0 < g)
    (A : ℕ → ℝ) (length : ℕ → ℕ) (mean : ℕ → ℝ) (large : Tendsto A atTop atTop)
    (volume : Tendsto (fun m => (r.factorial:ℝ)*(length m:ℝ)/(A m)^r) atTop (𝓝 V))
    (filtered : Tendsto mean atTop (𝓝 γ))
    (strict : ((1+1/(r:ℝ))*(h-ξ*γ)/V^(1/(r:ℝ))-g)/(k:ℝ)^(1/(r:ℝ)) < ρ) :
    let q := 1/(r:ℝ)
    let c := 1/((r.factorial:ℝ)*g^r)
    ∀ᶠ m : ℕ in atTop, let L := (length m:ℝ)
      (k:ℝ)*(L*A m*(h-ξ*mean m)+L*overhead-((c⁻¹)^q*L^(q+1)/(q+1)-L*(W+2))) <
        ρ*(monomialWeight r (k*length m):ℝ) := by
  intro q c
  let κ := (k:ℝ)^q
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have κpos : 0 < κ := Real.rpow_pos_of_pos kp q
  have data : Tendsto (fun m => (r.factorial:ℝ)*((k*length m:ℕ):ℝ)/(A m)^r) atTop (𝓝 (k*V)) := by
    simpa only [Nat.cast_mul,mul_div_assoc,mul_left_comm] using volume.const_mul (k:ℝ)
  have margin : (1+1/(r:ℝ))*(h-ξ*γ)/((k:ℝ)*V)^q-g/κ < ρ := by
    change ((1+1/(r:ℝ))*(h-ξ*γ)/V^q-g)/κ < ρ at strict
    rw [Real.mul_rpow kp.le hV.le]
    change _/(κ*V^q)-g/κ < ρ
    rwa [sub_div,div_div,mul_comm (V^q) κ] at strict
  have est := jetCuttingMargin r hr ((k:ℝ)*V) (g/κ) h ξ γ ρ (W+overhead)
    (mul_pos kp hV) (div_pos hg κpos) A (fun m => k*length m) mean large data filtered margin
  have root (x : ℝ) (hx : 0 < x) : (x^r)^q=x := by
    rw [← Real.rpow_natCast_mul hx.le]; dsimp [q]; simp [(Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne']
  have coeff (x : ℝ) (hx : 0 < x) :
      ((1/((r.factorial:ℝ)*x^r))⁻¹)^q = (r.factorial:ℝ)^q*x := by
    rw [one_div,inv_inv,Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hx.le _),root x hx]
  have scale : (k:ℝ)^(q+1) = κ*k := Real.rpow_add_one kp.ne' _
  filter_upwards [est] with m cut
  change ((k*length m:ℕ):ℝ)*A m*(h-ξ*mean m) -
      (((1/((r.factorial:ℝ)*(g/κ)^r))⁻¹)^q*((k*length m:ℕ):ℝ)^(q+1)/(q+1) -
      ((k*length m:ℕ):ℝ)*(W+overhead+2)) < _ at cut
  simp only [Nat.cast_mul,coeff _ (div_pos hg κpos),Real.mul_rpow kp.le (Nat.cast_nonneg (length m)),scale] at cut
  dsimp only [c]
  rw [coeff g hg]
  convert cut using 1
  have hq : 0 < q := one_div_pos.mpr (Nat.cast_pos.mpr hr)
  field_simp [κpos.ne', (show 0 < q+1 by linarith).ne']
  ring


/-- Finite comparison of the original height, the extracted column
weights, the real determinant saving, and the integral divisibility. -/
def hilbertJetBudget (r : ℕ) (h ξ w Dξ ρ : ℝ) (H : ℕ → ℕ → ℕ) (A B : ℕ) : Prop :=
  let L := H A B
  let orders := ∑ k ∈ Finset.Icc 1 (min (A/2) B), (H (A-2*k) (B-k) : ℝ)
  let q := 1/(r:ℝ)
  let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
  (L:ℝ)*A*h-ξ*orders - ((c⁻¹)^q*(L:ℝ)^(q+1)/(q+1)-(L:ℝ)*((r:ℝ)*w+(1-ξ)+2)) <
    ρ*(monomialWeight r L : ℝ)

/-- Finite comparison on k copies of the projected columns. The overhead
is the fixed additional height exponent per lifted column. -/
def hilbertMultiplicityBudget (r k : ℕ) (overhead : ℝ) (h ξ w Dξ ρ : ℝ) (H : ℕ → ℕ → ℕ) (A B : ℕ) : Prop :=
  let L := H A B
  let orders := ∑ k ∈ Finset.Icc 1 (min (A/2) B), (H (A-2*k) (B-k) : ℝ)
  let q := 1/(r:ℝ)
  let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
  (k:ℝ)*((L:ℝ)*A*h-ξ*orders+(L:ℝ)*overhead - ((c⁻¹)^q*(L:ℝ)^(q+1)/(q+1)-(L:ℝ)*((r:ℝ)*w+(1-ξ)+2))) <
    ρ*(monomialWeight r (k*L) : ℝ)

/-- For a sequence of varying branches of the same ray volume. All
Hilbert values at a given scale come from that scale's branch. -/
theorem movingMultiplicityMargin (r k : ℕ) (hk : 0 < k) (overhead : ℝ) (hr : 0 < r) {H : ℕ → ℕ → ℕ → ℕ} (volForm : ℝ → ℝ → ℝ)
    (rays : MovingHilbertRays r volForm H) (mono : ∀ m {a b a' b'}, a ≤ a' → b ≤ b' → H m a b ≤ H m a' b')
    (cont : Continuous (fun p : ℝ × ℝ => volForm p.1 p.2))
    (hom : ∀ c a b, volForm (c*a) (c*b) = c^r*volForm a b)
    (positive : ∀ {x y}, 0 < x → 0 < y → 0 < volForm x y)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    let t := (b:ℝ)/a
    jointThreshold r (volForm 1 t) h ξ (filtrationMean volForm t) w Dξ/(k:ℝ)^(1/(r:ℝ)) < ρ →
    ∀ᶠ m : ℕ in atTop, hilbertMultiplicityBudget r k overhead h ξ w Dξ ρ (H m) (m*a) (m*b) := by
  intro t strict
  let V := volForm 1 t
  let q := 1/(r:ℝ)
  let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
  let A := fun m : ℕ => ((m*a : ℕ) : ℝ)
  let L := fun m => H m (m*a) (m*b)
  let orders := fun m => ∑ k ∈ Finset.Icc 1 (min (m*a/2) (m*b)), (H m (m*a-2*k) (m*b-k) : ℝ)
  let mean := fun m => orders m/(A m*L m)
  let g := w*((1-ξ)/Dξ)^q
  have apos : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have vp : 0 < V := positive zero_lt_one (div_pos (Nat.cast_pos.mpr hb) apos)
  have ratio : 0 < (1-ξ)/Dξ := div_pos (sub_pos.mpr hξ) hD
  have gp : 0 < g := mul_pos hw (Real.rpow_pos_of_pos ratio _)
  have grow : Tendsto A atTop atTop := by
    simpa [A] using tendsto_natCast_atTop_atTop.atTop_mul_const apos
  have ray : volForm a b/(a:ℝ)^r = V := by
    apply (div_eq_iff (pow_ne_zero _ apos.ne')).mpr
    have eqn := hom (a:ℝ) 1 t
    simpa [t,V,mul_div_cancel₀ _ apos.ne',mul_comm] using eqn
  have vol : Tendsto (fun m => (r.factorial:ℝ)*(L m:ℝ)/(A m)^r) atTop (𝓝 V) := by
    rw [← ray]
    apply ((rays a b ha hb id tendsto_id).div_const ((a:ℝ)^r)).congr'
    filter_upwards with m
    simp only [A,L,id_eq,Nat.cast_mul,mul_pow,Nat.mul_comm a m,Nat.mul_comm b m,div_div]
  have filt : Tendsto mean atTop (𝓝 (filtrationMean (volForm) t)) :=
    movingFiltrationMean rays mono cont hom a b ha hb (positive apos (Nat.cast_pos.mpr hb))
  have leading : 1/((r.factorial:ℝ)*g^r) = c := by
    have e : (((1-ξ)/Dξ)^q)^r = (1-ξ)/Dξ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ratio.le]
      simp [q,(Nat.cast_pos.mpr hr : 0 < (r:ℝ)).ne']
    dsimp only [g,c]
    rw [mul_pow,e]
    field_simp
  have margin := pairedMultiplicityMargin r k hr hk V g h ξ _ ρ ((r:ℝ)*w+(1-ξ)) overhead vp gp A L mean grow vol filt strict
  dsimp only at margin
  rw [leading] at margin
  filter_upwards [margin,grow.eventually_gt_atTop 0,vol.eventually (lt_mem_nhds vp)] with m budget am vm
  have lp : 0 < (L m:ℝ) := by
    by_contra! z
    have zero := le_antisymm z (Nat.cast_nonneg _)
    simp [zero] at vm
  have replace : (L m:ℝ)*A m*(h-ξ*mean m) = (L m:ℝ)*A m*h-ξ*orders m := by
    dsimp only [mean]
    field_simp [am.ne',lp.ne']
  rw [replace] at budget
  exact budget

/-- For a sequence of varying branches of the same ray volume. All
Hilbert values at a given scale come from that scale's branch. -/
theorem movingJetCuttingMargin (r : ℕ) (hr : 0 < r) {H : ℕ → ℕ → ℕ → ℕ} (volForm : ℝ → ℝ → ℝ)
    (rays : MovingHilbertRays r volForm H) (mono : ∀ m {a b a' b'}, a ≤ a' → b ≤ b' → H m a b ≤ H m a' b')
    (cont : Continuous (fun p : ℝ × ℝ => volForm p.1 p.2))
    (hom : ∀ c a b, volForm (c*a) (c*b) = c^r*volForm a b)
    (positive : ∀ {x y}, 0 < x → 0 < y → 0 < volForm x y)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    let t := (b:ℝ)/a
    jointThreshold r (volForm 1 t) h ξ (filtrationMean volForm t) w Dξ < ρ →
    ∀ᶠ m : ℕ in atTop, hilbertJetBudget r h ξ w Dξ ρ (H m) (m*a) (m*b) := by
  intro t strict
  have cut := movingMultiplicityMargin r 1 one_pos 0 hr volForm rays mono cont hom positive
    a b ha hb h ξ w Dξ ρ hξ hw hD (by simpa using strict)
  simpa only [hilbertMultiplicityBudget,hilbertJetBudget,Nat.cast_one,one_mul,mul_zero,add_zero] using cut

/-- On a fixed actual branch and a positive rational bidegree ray. Both
the column count and the sum of filtration orders are the Hilbert
values of this branch. The prime contribution uses the exact integer
s_r(ℓ); the real contribution has the rank coefficient from the strips. -/
theorem branchJetCuttingMargin {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (r : ℕ) (hr : 0 < r) (rank : Algebra.trdeg ℂ K = r) :
    ∃ d, MixedDegrees D r d ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ h ξ w Dξ ρ : ℝ,
      ξ < 1 → 0 < w → 0 < Dξ →
      let t := (b : ℝ)/a
      let V := mixedVolume r d 1 t
      let q := 1/(r:ℝ)
      let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
      jointThreshold r V h ξ (filtrationMean (mixedVolume r d) t) w Dξ < ρ →
      ∀ᶠ m : ℕ in atTop, let A : ℝ := (m*a : ℕ)
        let L := biHilbert D.a D.b (m*a) (m*b)
        let orders := ∑ k ∈ Finset.Icc 1 (min (m*a/2) (m*b)), (biHilbert D.a D.b (m*a-2*k) (m*b-k) : ℝ)
        (L:ℝ)*A*h-ξ*orders - ((c⁻¹)^q*(L:ℝ)^(q+1)/(q+1)-(L:ℝ)*((r:ℝ)*w+(1-ξ)+2)) <
        ρ*(monomialWeight r L : ℝ) := by
  obtain ⟨d,deg,diagonal⟩ := existsMixedDegrees D rank
  refine ⟨d,deg,?_⟩
  intro a b ha hb h ξ w Dξ ρ hξ hw hD t V q c strict
  apply movingJetCuttingMargin r hr (H := fun _ => biHilbert D.a D.b) (mixedVolume r d) _
    (fun _ {_ _ _ _} hl hs => branchBiHilbertMono D hl hs) _ (mixedVolume_homogeneous r d)
    (fun hx hy => mixedVolume_pos diagonal hx hy) a b ha hb h ξ w Dξ ρ hξ hw hD strict
  · intro i j hi hj k hk
    exact (deg i j hi hj).comp hk
  · unfold mixedVolume
    fun_prop

end
end SquareFreeQuintic
