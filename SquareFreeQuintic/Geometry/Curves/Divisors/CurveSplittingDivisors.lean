/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveIdealGenerators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Bounded house divisors of a rational integer in any bounded-degree splitting field. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset NumberField
open scoped NumberField
noncomputable section

/-- Both the number being divided and all conjugates may grow as X^e. The
constant is uniform in m, in the principal ideal and in the field. -/
theorem curveSplittingFieldDivisors (D e : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 1≤X →
      ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K≤D →
      ∀ m : ℕ, m≠0 → (m:ℝ)≤X^e →
      ∃ Z : Finset (𝓞 K), (Z.card:ℝ)≤B*X^ε ∧
        ∀ x : 𝓞 K, x∣(m:𝓞 K) → house (x:K)≤X^e → x∈Z := by
  classical
  let δ := ε/((D:ℝ)+e+1)
  have pd : 0<δ := div_pos pos (by positivity)
  obtain ⟨B,bp,ideals⟩ := curveIdealDivisorEstimate D pd
  let W := 1+(e:ℝ)/(δ*Real.log 2)
  let C := (((D:ℝ)+1)*W+1)*17^2
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have wp : 0<W := by dsimp [W]; positivity
  have cp : 0<C := by dsimp [C]; positivity
  refine ⟨B*C^D,by positivity,?_⟩
  intro X one K _ _ deg m nz size
  have xp := zero_lt_one.trans_le one
  have xd := Real.one_le_rpow one pd.le
  let h := ⌈Real.logb 2 (X^e)⌉₊
  have dyadic : X^e≤(2:ℝ)^h := by
    rw [←Real.rpow_natCast 2 h]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (pow_pos xp e)).mp (Nat.le_ceil _)
  have rounds : (h:ℝ)≤W*X^δ := by
    have hceil : (h:ℝ)≤Real.logb 2 (X^e)+1 := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) (one_le_pow₀ one (n := e)))).le
    rw [Real.logb_pow,Real.logb] at hceil
    have l := Real.log_le_rpow_div xp.le pd
    have bound : (e:ℝ)*(Real.log X/Real.log 2) ≤ ((e:ℝ)/(δ*Real.log 2))*X^δ := calc
      _ ≤ (e:ℝ)*((X^δ/δ)/Real.log 2) := by gcongr
      _ = _ := by ring
    dsimp only [W]
    nlinarith only [hceil,bound,xd]
  let n := ((D*h+h+1)*17^2)^D
  have pack : (n:ℝ)≤ C^D*X^(δ*D) := by
    have b : (((D:ℝ)*h+h+1)*17^2)≤C*X^δ := by
      dsimp [C]
      have := mul_le_mul_of_nonneg_left rounds (by positivity : 0≤(D:ℝ)+1)
      nlinarith only [this,xd]
    dsimp only [n]
    push_cast
    rw [Real.rpow_mul xp.le,Real.rpow_natCast,←mul_pow]
    norm_num at b
    exact pow_le_pow_left₀ (by positivity) b _
  obtain ⟨U,num,all⟩ := ideals K deg m nz
  choose V vCard covers using curveIdealGeneratorCount K D h deg
  let Z := U.biUnion V
  refine ⟨Z,?_,?_⟩
  · have card : Z.card≤U.card*n := card_biUnion_le.trans ((sum_le_sum (fun i _ => vCard i)).trans_eq (by simp [n]))
    have mBound : (m:ℝ)^δ≤X^((e:ℝ)*δ) := by
      rw [Real.rpow_mul xp.le,Real.rpow_natCast]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) size pd.le
    have expBound : (e:ℝ)*δ+δ*D≤ε := by
      have eqn : ((D:ℝ)+e+1)*δ=ε := mul_div_cancel₀ _ (by positivity)
      linarith
    calc
      (Z.card:ℝ) ≤ (U.card:ℝ)*(n:ℝ) := by exact_mod_cast card
      _ ≤ (B*X^((e:ℝ)*δ))*(C^D*X^(δ*D)) := mul_le_mul (num.trans (mul_le_mul_of_nonneg_left mBound bp.le))
        pack (Nat.cast_nonneg _) (by positivity)
      _ = (B*C^D)*X^((e:ℝ)*δ+δ*D) := by rw [Real.rpow_add xp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one expBound) (by positivity)
  · intro x div ht
    have live : x≠0 := by
      rintro rfl
      exact (Nat.cast_ne_zero.mpr nz : (m:𝓞 K)≠0) (zero_dvd_iff.mp div)
    exact mem_biUnion.mpr ⟨Ideal.span {x},all _ (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr div),
      covers _ x live rfl (ht.trans dyadic)⟩

/-- Each pair of independent linear values selects at most one integer
parameter pair. This version allows both factors to be irrational. -/
theorem curveSplittingFactorParameters (D e : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 1≤X →
      ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K≤D →
      ∀ m : ℕ, m≠0 → (m:ℝ)≤X^e → ∀ a b c d : 𝓞 K, a*d-b*c≠0 →
      ∃ Z : Finset (ℤ×ℤ), (Z.card:ℝ)≤B*X^ε ∧
        ∀ s t : ℤ, let u := a*s+b*t; let v := c*s+d*t
          u∣(m:𝓞 K) → v∣(m:𝓞 K) → house (u:K)≤X^e → house (v:K)≤X^e → (s,t)∈Z := by
  classical
  obtain ⟨B,bp,est⟩ := curveSplittingFieldDivisors D e (ε/2) (by linarith)
  refine ⟨B^2,by positivity,?_⟩
  intro X one K _ _ deg m nz size a b c d det
  obtain ⟨U,num,covers⟩ := est X one K deg m nz size
  let label (w : ℤ×ℤ) := (a*w.1+b*w.2,c*w.1+d*w.2)
  have inj : Function.Injective label := by
    rintro ⟨s,t⟩ ⟨j,k⟩ eqn
    obtain ⟨l,r⟩ : a*s+b*t=a*j+b*k ∧ c*s+d*t=c*j+d*k := Prod.mk.inj eqn
    have x : (a*d-b*c)*((s:𝓞 K)-j)=0 := by linear_combination d*l-b*r
    have y : (a*d-b*c)*((t:𝓞 K)-k)=0 := by linear_combination a*r-c*l
    exact Prod.ext (Int.cast_injective (α := 𝓞 K) (sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left det)))
      (Int.cast_injective (α := 𝓞 K) (sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left det)))
  let Z := (U ×ˢ U).preimage label inj.injOn
  refine ⟨Z,?_,fun s t l r hl hr => mem_preimage.mpr (mem_product.mpr ⟨covers _ l hl,covers _ r hr⟩)⟩
  have card : Z.card≤U.card*U.card := by dsimp only [Z]; rw [card_preimage,←card_product]; exact card_filter_le ..
  calc
    (Z.card:ℝ) ≤ (U.card:ℝ)^2 := by rw [pow_two]; exact_mod_cast card
    _ ≤ (B*X^(ε/2))^2 := pow_le_pow_left₀ (by positivity) num _
    _ = B^2*X^ε := by rw [mul_pow,←Real.rpow_natCast (X^(ε/2)) 2,←Real.rpow_mul (zero_le_one.trans one)]; norm_num

end
end SquareFreeQuintic
