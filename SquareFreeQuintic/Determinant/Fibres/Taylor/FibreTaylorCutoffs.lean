/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreSchemeJets
public import SquareFreeQuintic.Determinant.Taylor.Jets.JetCutoffs

/-! The time coordinate of weight one in the single-base Taylor count. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section

/-- The sum of the directional jet ranks over all admissible time degrees.
At time degree j the available directional weight is Z-j. -/
def fibreTaylorRank (H : ℕ → ℕ) (w Z : ℝ) : ℕ :=
  ∑ j ∈ range ⌈Z⌉₊, H ⌈(Z-(j:ℝ))/w⌉₊

/-- The actual strict weight cutoff splits into the indicated time degrees
and their corresponding strict directional degree cutoffs. -/
theorem fibreTaylorMonomialCutoff {σ : Type*} [Fintype σ] (w Z : ℝ) (hw : 0 < w)
    (a : Option σ →₀ ℕ) :
    a ∈ jetExponents (Option.elim' 1 (fun _ : σ => w)) Z ↔
      a none < ⌈Z⌉₊ ∧ (∑ i : σ, a (some i)) < ⌈(Z-(a none:ℝ))/w⌉₊ := by
  let q := Option.elim' (1:ℝ) (fun _ : σ => w)
  have pos (i : Option σ) : 0 < q i := by cases i <;> simp [q,hw]
  have weight : Finsupp.weight q a = (a none:ℝ)+((∑ i : σ, a (some i):ℕ):ℝ)*w := by
    rw [Finsupp.weight_eq_sum,Fintype.sum_option]
    simp only [q,Option.elim'_some,Option.elim'_none,nsmul_eq_mul,mul_one,←sum_mul,←Nat.cast_sum]
  change a ∈ jetExponents q Z ↔ _
  simp only [memJetExponents pos,weight,Nat.lt_ceil,lt_div_iff₀ hw]
  have nonneg : 0 ≤ ((∑ i : σ, a (some i):ℕ):ℝ)*w := by positivity
  constructor
  · intro h
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨_,h⟩
    linarith

private theorem shiftedJetBound (H : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a)
    (asymptotic : ∀ᶠ n : ℕ in atTop, (H n:ℝ) ≤ a*(n:ℝ)^k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (H n:ℝ) ≤ a*((n:ℝ)+B)^k := by
  obtain ⟨N,estimate⟩ := eventually_atTop.mp asymptotic
  let s : ℝ := ∑ n ∈ range N, (H n:ℝ)
  let B := 1+s/a
  have s0 : 0 ≤ s := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have B1 : 1 ≤ B := le_add_of_nonneg_right (div_nonneg s0 ha.le)
  refine ⟨B,zero_le_one.trans B1,fun n => ?_⟩
  have nb : (n:ℝ) ≤ (n:ℝ)+B := le_add_of_nonneg_right (zero_le_one.trans B1)
  by_cases large : N ≤ n
  · exact (estimate n large).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) nb _) ha.le)
  · have hsn : (H n:ℝ) ≤ s := single_le_sum (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (lt_of_not_ge large))
    have sB : s ≤ a*B := by
      dsimp only [B]
      rw [mul_add,mul_one,mul_div_cancel₀ s ha.ne']
      linarith
    have big := le_self_pow₀ (B1.trans (le_add_of_nonneg_left (Nat.cast_nonneg n))) hk.ne'
    exact hsn.trans (sB.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans big) ha.le))

private theorem timePowerSum (k M : ℕ) (C : ℝ) (hC : (M:ℝ) ≤ C+1) :
    ∑ j ∈ range M, (C-(j:ℝ))^k ≤ (C+1)^(k+1)/((k:ℝ)+1) := by
  let D := C+1-(M:ℝ)
  have d0 : 0 ≤ D := sub_nonneg.mpr hC
  have h (j : ℕ) (hj : j ∈ range M) : C-((M-1-j:ℕ):ℝ) = D+(j:ℝ) := by
    have lt := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ M-1),Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
    dsimp only [D]
    ring
  have reflection := Finset.sum_range_reflect (fun j : ℕ => (C-(j:ℝ))^k) M
  have sumEq : (∑ j ∈ range M, (C-(j:ℝ))^k) = ∑ j ∈ range M, (D+(j:ℝ))^k := by
    refine reflection.symm.trans (sum_congr rfl (fun j hj => ?_))
    rw [h j hj]
  have mono : MonotoneOn (fun x : ℝ => x^k) (Set.Icc D (D+(M:ℝ))) :=
    fun x hx y _ xy => pow_le_pow_left₀ (d0.trans hx.1) xy _
  have integrate := mono.sum_le_integral
  rw [integral_pow] at integrate
  have endpoint : D+(M:ℝ) = C+1 := sub_add_cancel ..
  rw [sumEq]
  refine integrate.trans ?_
  rw [endpoint]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_self _ (pow_nonneg d0 _)

/-- Adjoining the time coordinate changes quadratic centre growth into
cubic weighted rank growth. The general formula also treats a curve base.
The shift absorbs the finitely many small directional truncations. -/
theorem fibreTaylorRankUpper (H : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (a w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (asymptotic : ∀ᶠ n : ℕ in atTop, (H n:ℝ) ≤ a*(n:ℝ)^k) :
    ∃ W : ℝ, 0 ≤ W ∧ fibreTaylorRank H w 0 = 0 ∧ ∀ Z : ℝ, 1 ≤ Z →
      (fibreTaylorRank H w Z : ℝ) ≤ (a/(((k:ℝ)+1)*w^k))*(Z+W)^(k+1) := by
  obtain ⟨B,hB,bound⟩ := shiftedJetBound H k hk a ha asymptotic
  let W := w*(1+B)+1
  refine ⟨W,by dsimp [W]; positivity,by simp [fibreTaylorRank],fun Z hz => ?_⟩
  let M := ⌈Z⌉₊
  let C := Z+w*(1+B)
  have edge : (M:ℝ) ≤ C+1 := by
    have c := (Nat.ceil_lt_add_one (zero_le_one.trans hz)).le
    dsimp only [M,C]
    linarith [mul_nonneg hw.le (add_nonneg zero_le_one hB)]
  have each (j : ℕ) (hj : j ∈ range M) :
      (H ⌈(Z-(j:ℝ))/w⌉₊:ℝ) ≤ (a/w^k)*(C-(j:ℝ))^k := by
    have js : (j:ℝ) < Z := Nat.lt_ceil.mp (mem_range.mp hj)
    have ceil := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr js.le) hw.le)).le
    have size : (⌈(Z-(j:ℝ))/w⌉₊:ℝ)+B ≤ (C-(j:ℝ))/w := by
      calc
        _ ≤ (Z-(j:ℝ))/w+1+B := add_le_add_left ceil B
        _ = _ := by dsimp only [C]; field_simp; ring
    have pow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size k) ha.le
    refine (bound _).trans (pow.trans_eq ?_)
    rw [div_pow]
    ring
  have rbound := timePowerSum k M C edge
  rw [fibreTaylorRank,Nat.cast_sum]
  change (∑ j ∈ range M, (H ⌈(Z-(j:ℝ))/w⌉₊:ℝ)) ≤ _
  calc
    _ ≤ ∑ j ∈ range M, (a/w^k)*(C-(j:ℝ))^k := sum_le_sum each
    _ ≤ (a/w^k)*((C+1)^(k+1)/((k:ℝ)+1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left rbound (by positivity)
    _ = _ := by
      rw [show C+1=Z+W by dsimp [C,W]; ring]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- The sum of the actual centre ranks over time degrees admits
the finite cutoffs of the archimedean determinant estimate. -/
theorem fibreCentreLimitTaylorCutoffs {I : Ideal (MvPolynomial (Fin 5) ℂ)}
    {Q : MvPolynomial FibreCentrePluckerIndex ℂ} {e : ℕ} {m : Fin 5 → Fin 2 → ℕ}
    (hom : ∀ F ∈ I, ∀ n, MvPolynomial.homogeneousComponent n F ∈ I)
    (dim : affineDimension I = 3) (bound : fibreCentreSchemeCentreBound I Q e m) (o : Fin 5 → ℂ)
    (unit : ∀ j, o j ≠ 0) (i : Fin 5) (w : ℝ) (hw : 0 < w) :
    ∃ mo : ℕ, mo ≤ e ∧ (e < ∑ j, ∑ a, m a j → mo ≤ e-1) ∧ ∀ ε : ℝ, 0 < ε →
      let c := ((mo:ℝ)+ε)/(6*w^2)
      let R := fibreTaylorRank (fibreCentreSchemeJetRank I o i) w
      ∃ W : ℝ, 0 ≤ W ∧ ∀ ℓ : ℕ, ∃ Z : Fin ℓ → ℝ,
        (∀ j, (Z j = 0 ∨ 1 ≤ Z j) ∧ R (Z j) ≤ j.val) ∧
        (c⁻¹)^(1/3:ℝ)*(ℓ:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(ℓ:ℝ)*(W+2) ≤ ∑ j, Z j := by
  obtain ⟨mo,size,strict,upper⟩ := fibreCentreLimitJetUpper hom dim bound o unit i
  refine ⟨mo,size,strict,fun ε ep => ?_⟩
  intro c R
  have ap : 0 < ((mo:ℝ)+ε)/2 := by positivity
  have rhs : (mo:ℝ)/2+ε/2 = ((mo:ℝ)+ε)/2 := by ring
  obtain ⟨W,wn,zero,ranks⟩ := fibreTaylorRankUpper (fibreCentreSchemeJetRank I o i) 2 (by decide)
    (((mo:ℝ)+ε)/2) w ap hw (by rw [←rhs]; exact upper (ε/2) (by positivity))
  have coeff : ((mo:ℝ)+ε)/2 / ((((2:ℕ):ℝ)+1)*w^2) = c := by
    dsimp only [c]
    rw [div_div, ←mul_assoc]
    norm_num
  have rp : ∀ Z : ℝ, 1 ≤ Z → (R Z:ℝ) ≤ c*(Z+W)^3 := by
    intro Z hZ
    have hr := ranks Z hZ
    rw [coeff] at hr
    exact hr
  refine ⟨W,wn,fun ℓ => ?_⟩
  obtain ⟨Z,spec,save⟩ := finiteJetCutoffs 3 (by decide) c W (by dsimp [c]; positivity) wn R zero rp ℓ
  refine ⟨Z,fun j => ⟨(spec j).1,(spec j).2.1⟩,?_⟩
  simpa only [Nat.cast_ofNat] using save

end
end SquareFreeQuintic
