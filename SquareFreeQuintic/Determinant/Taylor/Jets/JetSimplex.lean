/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.WeightedJet
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace SquareFreeQuintic
open Finset MeasureTheory
noncomputable section
open scoped Classical

private theorem jet_weight_sum {σ : Type*} [Fintype σ] (w : σ → ℝ) (m : σ →₀ ℕ) :
    Finsupp.weight w m = ∑ i, w i*(m i : ℝ) := by
  rw [Finsupp.weight_eq_sum]
  simp [nsmul_eq_mul,mul_comm]

private theorem jet_band_volume (a w : ℝ) (ha : 0 ≤ a) (hw : 0 < w) :
    volume {x : ℝ | a ≤ |x| ∧ |x| < a+w} = ENNReal.ofReal (2*w) := by
  have eqn : {x : ℝ | a ≤ |x| ∧ |x| < a+w} = Set.Ico a (a+w) ∪ Set.Ioc (-(a+w)) (-a) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_Ico,Set.mem_Ioc,abs_of_nonneg hx]
      constructor <;> (intro h; first | exact Or.inl h | rcases h with h|h <;> constructor <;> linarith)
    · simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_Ico,Set.mem_Ioc,abs_of_neg (lt_of_not_ge hx)]
      constructor
      · intro h; right; constructor <;> linarith
      · rintro (h|h) <;> constructor <;> linarith
  have null : AEDisjoint volume (Set.Ico a (a+w)) (Set.Ioc (-(a+w)) (-a)) := by
    apply measure_mono_null (t := {(0:ℝ)}) _ (measure_singleton _)
    intro x h
    exact Set.mem_singleton_iff.mpr (by have := h.1.1; have := h.2.2; linarith)
  rw [eqn,measure_union₀ measurableSet_Ioc.nullMeasurableSet null,Real.volume_Ico,Real.volume_Ioc]
  rw [show a+w-a=w by ring,show -a - -(a+w)=w by ring,← ENNReal.ofReal_add hw.le hw.le]
  congr 1
  ring

private theorem jet_ball_volume {σ : Type*} [Fintype σ] (c : ℝ) (hc : 0 ≤ c) :
    volume {x : σ → ℝ | ∑ i, |x i| ≤ c} =
    ENNReal.ofReal ((2:ℝ)^(Fintype.card σ)*c^(Fintype.card σ)/(Fintype.card σ).factorial) := by
  cases isEmpty_or_nonempty σ with
  | inl h => simp [Measure.volume_pi_eq_dirac (0 : σ → ℝ), hc]
  | inr h =>
    have v := volume_sum_rpow_le (ι := σ) (p := 1) le_rfl c
    simp only [Real.rpow_one,div_one,Real.Gamma_nat_eq_factorial,one_add_one_eq_two,
      Real.Gamma_two,mul_one] at v
    rw [v,← ENNReal.ofReal_pow hc,← ENNReal.ofReal_mul (pow_nonneg hc _)]
    congr 1
    ring

/-- Reflect the rescaled half-open boxes across coordinate hyperplanes to give a two-sided
simplex estimate for arbitrary positive real weights. -/
theorem jetSimplexCount {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (Z : ℝ) (hZ : 1 ≤ Z) :
    let n := Fintype.card σ
    let den := (n.factorial : ℝ)*∏ i, w i
    (Z-1)^n/den ≤ ((jetExponents w Z).card : ℝ) ∧
    ((jetExponents w Z).card : ℝ) ≤ (Z+∑ i, w i)^n/den := by
  intro n den
  let band (m : σ →₀ ℕ) (i : σ) := {x : ℝ | w i*(m i : ℝ) ≤ |x| ∧ |x| < w i*(m i : ℝ)+w i}
  let cube (m : σ →₀ ℕ) := Set.univ.pi (band m)
  let T := jetExponents w Z
  let U := ⋃ m ∈ T, cube m
  let Δ (c : ℝ) := {x : σ → ℝ | ∑ i, |x i| ≤ c}
  let b := (2:ℝ)^n*∏ i, w i
  have bp : 0 < b := mul_pos (by positivity) (prod_pos fun i _ => hw i)
  have unit (m) : volume (cube m) = ENNReal.ofReal b := by
    rw [volume_pi_pi]
    simp only [band,jet_band_volume _ _ (mul_nonneg (hw _).le (Nat.cast_nonneg _)) (hw _)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (mul_pos (by norm_num : (0:ℝ)<2) (hw i)).le)]
    simp [b,n,prod_mul_distrib]
  have inband {x : ℝ} {m : σ →₀ ℕ} {i} (h : x ∈ band m i) : ⌊|x| / w i⌋₊ = m i := by
    apply (Nat.floor_eq_iff (div_nonneg (abs_nonneg _) (hw i).le)).mpr
    exact ⟨(le_div_iff₀ (hw i)).mpr (by linarith only [h.1]),(div_lt_iff₀ (hw i)).mpr (by nlinarith only [h.2])⟩
  have size : volume U = ENNReal.ofReal ((T.card : ℝ)*b) := by
    change volume (⋃ m ∈ T, cube m) = _
    rw [measure_biUnion_finset]
    · simp [unit,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    · intro m _ l _ ne
      apply Set.disjoint_left.mpr
      intro x hx hy
      apply ne
      ext i
      exact (inband (Set.mem_univ_pi.mp hx i)).symm.trans (inband (Set.mem_univ_pi.mp hy i))
    · intro m _
      apply MeasurableSet.univ_pi
      intro i
      exact (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_lt continuous_abs.measurable measurable_const)
  have above : U ⊆ Δ (Z+∑ i, w i) := by
    intro x hx
    obtain ⟨m,hm,hx⟩ := Set.mem_iUnion₂.mp hx
    have le := sum_le_sum (s := univ) (fun i _ => (Set.mem_univ_pi.mp hx i).2.le)
    rw [sum_add_distrib] at le
    exact le.trans (add_le_add_left (by simpa [jet_weight_sum] using ((memJetExponents hw m).mp hm).le) _)
  have below : Δ (Z-1) ⊆ U := by
    intro x hx
    let m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ⌊|x i| / w i⌋₊
    have val (i) : m i = ⌊|x i| / w i⌋₊ := rfl
    have lb (i) : w i*(m i : ℝ) ≤ |x i| := by
      rw [mul_comm,val]
      exact (le_div_iff₀ (hw i)).mp (Nat.floor_le (div_nonneg (abs_nonneg _) (hw i).le))
    apply Set.mem_iUnion₂.mpr
    refine ⟨m,(memJetExponents hw m).mpr ?_,Set.mem_univ_pi.mpr fun i => ?_⟩
    · rw [jet_weight_sum]
      exact lt_of_le_of_lt (sum_le_sum (fun i _ => lb i)) (lt_of_le_of_lt hx (by linarith))
    · refine ⟨lb i,?_⟩
      have lt := (div_lt_iff₀ (hw i)).mp (Nat.lt_floor_add_one (|x i|/w i))
      rw [val]; nlinarith only [lt]
  have lo := measure_mono (μ := volume) below
  have hi := measure_mono (μ := volume) above
  have allpos : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => (hw i).le
  have pd : 0 < den := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i)
  rw [size,jet_ball_volume _ (by linarith)] at lo
  rw [size,jet_ball_volume _ (by linarith)] at hi
  have low := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) bp.le)).mp lo
  have high := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hi
  have scale (z : ℝ) : (2:ℝ)^n*z^n/(n.factorial : ℝ) = z^n/den*b := by
    dsimp [b,den]
    have : (∏ i, w i) ≠ 0 := (prod_pos fun i _ => hw i).ne'
    field_simp
  rw [scale] at low high
  exact ⟨(mul_le_mul_iff_left₀ bp).mp low,(mul_le_mul_iff_left₀ bp).mp high⟩

/-- Translate a lowest-weight monomial into the strict simplex. Everything
outside its image misses at least one coordinate exponent. Each such strip
injects into that many copies of a simplex with one coordinate omitted. -/
theorem jetStripCount {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (a : σ →₀ ℕ) (Z : ℝ) :
    (jetExponents w Z).card-(jetExponents w (Z-Finsupp.weight w a)).card ≤
    ∑ i, a i*(jetExponents (fun j : {j // j ≠ i} => w j.val) Z).card := by
  classical
  let T := jetExponents w Z
  let S := jetExponents w (Z-Finsupp.weight w a)
  let shift : (σ →₀ ℕ) ↪ (σ →₀ ℕ) := ⟨(· + a),fun _ _ eq => add_right_cancel eq⟩
  have multiples : S.map shift = T.filter (a ≤ ·) := by
    ext m
    simp only [mem_map,mem_filter]
    constructor
    · rintro ⟨l,hl,rfl⟩
      refine ⟨(memJetExponents hw _).mpr ?_,le_add_self⟩
      change Finsupp.weight w (l+a) < Z
      rw [map_add]
      linarith [(memJetExponents hw _).mp hl]
    · rintro ⟨hm,ha⟩
      have eqn := tsub_add_cancel_of_le ha
      refine ⟨m-a,(memJetExponents hw _).mpr ?_,eqn⟩
      have eqw := congrArg (Finsupp.weight w) eqn
      rw [map_add] at eqw
      linarith [(memJetExponents hw _).mp hm]
  have counted := congrArg card multiples
  rw [card_map] at counted
  have split := T.card_filter_add_card_filter_not (a ≤ ·)
  let strips := fun i => T.filter fun m => m i < a i
  have cover : T.filter (fun m => ¬ a ≤ m) ⊆ univ.biUnion strips := by
    intro m hm
    obtain ⟨hm,notall⟩ := mem_filter.mp hm
    change ¬ ∀ i, a i ≤ m i at notall
    obtain ⟨i,hi⟩ := not_forall.mp notall
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hm,lt_of_not_ge hi⟩⟩
  have strip (i) : (strips i).card ≤ a i*(jetExponents (fun j : {j // j ≠ i} => w j.val) Z).card := by
    let τ := {j : σ // j ≠ i}
    let V := jetExponents (fun j : τ => w j.val) Z
    let cut (m : σ →₀ ℕ) : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m j.val
    have coord (m) (j : τ) : cut m j = m j.val := rfl
    have inside (m) (hm : m ∈ T) : cut m ∈ V := by
      apply (memJetExponents (fun j : τ => hw j.val) _).mpr
      have eqw := Fintype.sum_eq_add_sum_subtype_ne (fun j => w j*(m j : ℝ)) i
      rw [jet_weight_sum]
      simp only [coord]
      have lt := (memJetExponents hw _).mp hm
      rw [jet_weight_sum,eqw] at lt
      linarith [mul_nonneg (hw i).le (Nat.cast_nonneg (m i))]
    let f (m : ↥(strips i)) : Fin (a i) × ↥V :=
      (⟨m.val i,(mem_filter.mp m.property).2⟩,⟨cut m.val,inside _ (mem_filter.mp m.property).1⟩)
    have inj : Function.Injective f := by
      intro m l e
      apply Subtype.ext
      ext j
      by_cases eqn : j=i
      · subst j
        exact congrArg (fun x : Fin (a i) × ↥V => x.1.val) e
      · exact congrArg (fun x : Fin (a i) × ↥V => x.2.val (⟨j,eqn⟩ : τ)) e
    simpa [V] using Fintype.card_le_of_injective _ inj
  change T.card-S.card ≤ _
  calc
    T.card-S.card = (T.filter (fun m => ¬ a ≤ m)).card := by omega
    _ ≤ _ := (card_le_card cover).trans ((card_biUnion_le).trans (sum_le_sum fun i _ => strip i))

/-- The rank-difference coefficient is exactly the weight of the chosen
monomial divided by r! times the product of the r+1 original weights. The
fixed shift in Z contributes only lower powers. -/
theorem jetRankDifference {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (a : σ →₀ ℕ)
    (Z : ℝ) (hZ : 1 ≤ Z) :
    let r := Fintype.card σ-1
    (((jetExponents w Z).card-(jetExponents w (Z-Finsupp.weight w a)).card : ℕ) : ℝ) ≤
      Finsupp.weight w a*(Z+∑ i, w i)^r/((r.factorial : ℝ)*∏ i, w i) := by
  classical
  intro r
  let W := ∑ i, w i
  let P := ∏ i, w i
  have fact : (0:ℝ)<r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have prod : 0<P := prod_pos fun i _ => hw i
  have slice (i : σ) :
      ((jetExponents (fun j : {j // j ≠ i} => w j.val) Z).card : ℝ) ≤ w i*((Z+W)^r/((r.factorial : ℝ)*P)) := by
    let τ := {j : σ // j ≠ i}
    have dim : Fintype.card τ = r := by
      rw [Fintype.card_subtype_compl (fun j => j=i),Fintype.card_subtype_eq]
    have le := (jetSimplexCount (fun j : τ => w j.val) (fun j => hw j.val) Z hZ).2
    rw [dim] at le
    have ep : P = w i*∏ j : τ, w j.val := Fintype.prod_eq_mul_prod_subtype_ne w i
    have es : W = w i+∑ j : τ, w j.val := Fintype.sum_eq_add_sum_subtype_ne w i
    have rest : 0 < ∏ j : τ, w j.val := prod_pos fun j _ => hw j.val
    have nn : 0 ≤ ∑ j : τ, w j.val := sum_nonneg fun j _ => (hw j.val).le
    apply le.trans
    calc
      _ ≤ (Z+W)^r/((r.factorial : ℝ)*∏ j : τ, w j.val) := by
        gcongr; linarith [hw i]
      _ = _ := by rw [ep]; field_simp [(hw i).ne']
  have bound : (((jetExponents w Z).card-(jetExponents w (Z-Finsupp.weight w a)).card : ℕ) : ℝ) ≤
      ∑ i, (a i : ℝ)*((jetExponents (fun j : {j // j ≠ i} => w j.val) Z).card : ℝ) := by
    exact_mod_cast jetStripCount w hw a Z
  apply bound.trans
  calc
    _ ≤ ∑ i, (a i : ℝ)*(w i*((Z+W)^r/((r.factorial : ℝ)*P))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (slice i) (Nat.cast_nonneg _)
    _ = _ := by simp only [← mul_assoc,← sum_mul,jet_weight_sum]; simp_rw [mul_comm (a _ : ℝ)]; ring

private theorem jet_power_shift (n : ℕ) (W Z : ℝ) (nn : 0 ≤ W) (hZ : 1 ≤ Z) :
    (Z+W)^n-Z^n ≤ (W*n*(1+W)^(n-1))*Z^(n-1) := by
  have h := abs_pow_sub_pow_le (Z+W) Z n
  rw [abs_of_nonneg (by linarith : 0 ≤ Z+W),abs_of_nonneg (by linarith : 0 ≤ Z),
    max_eq_left (by linarith),add_sub_cancel_left,abs_of_nonneg nn] at h
  apply (le_abs_self _).trans (h.trans ?_)
  rw [mul_assoc (W*n),← mul_pow]
  gcongr
  nlinarith [mul_nonneg nn (sub_nonneg.mpr hZ)]

/-- The uncut simplex count including its one-order-smaller error, with a
constant fixed before the cutoff. Used for the five free variables. -/
theorem jetSimplexEstimate {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) :
    let n := Fintype.card σ
    let den := (n.factorial : ℝ)*∏ i, w i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z →
      |((jetExponents w Z).card : ℝ)-Z^n/den| ≤ C*Z^(n-1) := by
  intro n den
  let W := ∑ i, w i
  have nn : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
  have pd : 0 < den := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i)
  let K := W*n*(1+W)^(n-1)
  have kn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(K+n)/den,by positivity,?_⟩
  intro Z hZ
  obtain ⟨lo,hi⟩ := jetSimplexCount w hw Z hZ
  have upper := jet_power_shift n W Z nn hZ
  have lower := abs_pow_sub_pow_le Z (Z-1) n
  rw [abs_of_nonneg (by linarith : 0 ≤ Z),abs_of_nonneg (by linarith : 0 ≤ Z-1),max_eq_left (by linarith),
    sub_sub_cancel,abs_one,one_mul] at lower
  have zpos : 0 ≤ Z^(n-1) := pow_nonneg (by linarith) _
  change (Z-1)^n/den ≤ _ at lo
  change _ ≤ (Z+W)^n/den at hi
  rw [div_le_iff₀ pd] at lo
  rw [le_div_iff₀ pd] at hi
  change _ ≤ K*Z^(n-1) at upper
  rw [sub_div' pd.ne',abs_div,abs_of_pos pd,div_mul_eq_mul_div,div_le_div_iff_of_pos_right pd,abs_le]
  constructor <;> nlinarith [mul_nonneg kn zpos,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) zpos,(le_abs_self _).trans lower]

/-- Uniform rank bound for every attained lowest weight at most D.
All weights are real; the leading coefficient is D divided by r!∏w. -/
theorem jetRankEstimate {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ) (hD : 0 ≤ D) :
    let r := Fintype.card σ-1
    let den := (r.factorial : ℝ)*∏ i, w i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : σ →₀ ℕ, Finsupp.weight w a ≤ D → ∀ Z : ℝ, 1 ≤ Z →
      (((jetExponents w Z).card-(jetExponents w (Z-Finsupp.weight w a)).card : ℕ) : ℝ) ≤
        D*Z^r/den+C*Z^(r-1) := by
  intro r den
  let W := ∑ i, w i
  have nn : 0 ≤ W := sum_nonneg fun i _ => (hw i).le
  have pd : 0 < den := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (prod_pos fun i _ => hw i)
  let K := W*r*(1+W)^(r-1)
  have kn : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨D*K/den,by positivity,?_⟩
  intro a ha Z hZ
  apply (jetRankDifference w hw a Z hZ).trans
  have shift := jet_power_shift r W Z nn hZ
  change _ ≤ K*Z^(r-1) at shift
  have top : 0 ≤ (Z+W)^r := pow_nonneg (by linarith) _
  change Finsupp.weight w a*(Z+W)^r/den ≤ _
  rw [div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right pd]
  nlinarith [mul_le_mul_of_nonneg_right ha top,mul_le_mul_of_nonneg_left shift hD]

end
end SquareFreeQuintic
