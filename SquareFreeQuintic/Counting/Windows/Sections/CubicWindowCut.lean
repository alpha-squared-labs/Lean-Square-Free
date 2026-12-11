/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection
public import SquareFreeQuintic.Counting.Windows.Sections.CubicWindowBudget
public import SquareFreeQuintic.Counting.Windows.Threefolds.ThreefoldQuadraticWindow

@[expose] public section
namespace SquareFreeQuintic
open OAI.QuarticPowerFree Filter
open scoped NumberField
noncomputable section
universe u

/-- At any strictly admissible (3,1) threshold the cut works for
every sample of every subsequent paired image of the indicated dimension. -/
theorem cubicWindowCutAt {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b : ℕ) (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w) (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B)
    (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) :
    let t := (b:ℝ)/a
    cubicWindowThreshold r t ξ w ((hi+t*(5-2*lo))/5) < ρ →
      pairedImageCellCut.{u} T θ r bound a b 3 1 hi lo w ρ H J B left right I := by
  intro t strict
  apply rightLinearInterpolatedSection T θ model r bound a b 3 6 hr ha hb (cubicLinearInterpolation _ (by omega))
    hi lo ξ w ρ H J B hξ₀ hξ hw hH hJ hB left right I axis
  simpa only [cubicWindowThreshold,t,Nat.cast_ofNat,show (3-2:ℕ) = 1 by decide,Nat.cast_one,one_mul] using strict

/-- The fixed (3,1) rows with their respective prime product and
original height bounds. No birationality condition is needed. -/
theorem cubicWindowFixedCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5)
    (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) :
    let t := (b:ℝ)/a
    cubicWindowFixedRow r t ξ w ((hi+t*(5-2*lo))/5) ρ →
      pairedImageCellCut.{u} T θ r bound a b 3 1 hi lo w ρ H J B left right I := by
  intro t row
  have params : (r=2 ∨ r=3) ∧ 0 ≤ ξ ∧ ξ < 1 ∧ 0 < w := by
    rcases row with ⟨rfl,rfl,_,cases⟩ | ⟨rfl,rfl,_,cases⟩ | ⟨rfl,rfl,_,cases⟩ <;>
      rcases cases with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> norm_num
  exact cubicWindowCutAt T θ model r bound a b params.1 ha hb hi lo ξ w ρ H J B params.2.1 params.2.2.1
    params.2.2.2 hH hJ hB left right I axis (cubicWindowFixedBudget row)

/-- Select the ray before fixing the degree, scale, branch
or finite sample, and attain the B₃* at every η. -/
theorem cubicWindowLowCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (η H J B : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) :
    let ρ := lowThreefoldExponent η
    pairedImageCellCut.{u} T θ 3 bound 2 1 3 1 η η 0.15605 ρ H J B left right I ∨
    pairedImageCellCut.{u} T θ 3 bound 5 3 3 1 η η 0.15605 ρ H J B left right I := by
  intro ρ
  let line := 0.06831+0.017*max (1.245-η) 0-0.016*max (η-1.245) 0
  obtain ⟨half,threeFifths⟩ := cubicWindowLowBudgets η
  rcases le_total 0.06865 line with le | ge
  · left
    apply cubicWindowCutAt T θ model 3 bound 2 1 (Or.inr rfl) (by decide) (by decide)
      η η (1-5*0.15605) 0.15605 ρ H J B (by norm_num) (by norm_num) (by norm_num) hH hJ hB left right I axis
    have cap : 0.06865 ≤ ρ := by change _ ≤ max _ (min _ line); rw [min_eq_left le]; exact le_max_right ..
    simpa only [Nat.cast_one,Nat.cast_ofNat] using half.trans_le cap
  · right
    apply cubicWindowCutAt T θ model 3 bound 5 3 (Or.inr rfl) (by decide) (by decide)
      η η (1-5*0.15605) 0.15605 ρ H J B (by norm_num) (by norm_num) (by norm_num) hH hJ hB left right I axis
    have cap : line ≤ ρ := by change _ ≤ max _ (min _ line); rw [min_eq_right ge]; exact le_max_right ..
    exact threeFifths.trans_le cap

/-- The two sides of the middle-window r₃. Q₂ at t=3/5 is
the competing birational (2,1) budget on the upper side. -/
def middleThreefoldExponent (upper : Bool) (α : ℝ) : ℝ :=
  let w : ℝ := 0.15605
  let H := fun t : ℝ => (α+t*(5-2*α))/5
  let Q := fun l : ℕ => fun t z D : ℝ => jointThreshold 3 (pairedVolume 3 l 1 1 t) (H t)
    (1-z) (filtrationMean (pairedVolume 3 l 1) t) w D
  let δ : ℝ := 0.000001
  if upper then max (max 0.0652 (Q 3 (7/10) (5*w) (6*w)+δ)) (Q 2 (3/5) (4*w) (4*w)+δ)
  else max 0.06725 (Q 3 (3/5) (5*w) (6*w)+δ)

/-- The (3,1) cut works on both sides of the middle-window
breakpoint. Both one-sided choices apply at α=1.33. -/
theorem cubicWindowMiddleCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (upper : Bool) (α H J B : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) :
    pairedImageCellCut.{u} T θ 3 bound (if upper then 10 else 5) (if upper then 7 else 3) 3 1
      α α 0.15605 (middleThreefoldExponent upper α) H J B left right I := by
  let w : ℝ := 0.15605
  have contact : max (6*w) (1-(1-5*w)+w) = 6*w := by norm_num [w]
  cases upper
  · apply cubicWindowCutAt T θ model 3 bound 5 3 (Or.inr rfl) (by decide) (by decide) α α (1-5*w) w _
      H J B (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) hH hJ hB left right I axis
    simp only [cubicWindowThreshold,contact,middleThreefoldExponent,Bool.false_eq_true,ite_false,Nat.cast_ofNat]
    apply lt_of_lt_of_le _ (le_max_right ..)
    exact lt_add_of_pos_right _ (by norm_num)
  · apply cubicWindowCutAt T θ model 3 bound 10 7 (Or.inr rfl) (by decide) (by decide) α α (1-5*w) w _
      H J B (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) hH hJ hB left right I axis
    simp only [cubicWindowThreshold,contact,middleThreefoldExponent,ite_true,Nat.cast_ofNat]
    apply lt_of_lt_of_le _ ((le_max_right ..).trans (le_max_left ..))
    exact lt_add_of_pos_right _ (by norm_num)

/-- On the upper side, the same r₃ also cuts the
birational (2,1) competitor at t=3/5 and z=4w. -/
theorem quadraticWindowMiddleCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound : ℕ) (α H J B : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 2 1 →
        pairedClassSampleSection T θ Z 3 5 3 m α α 0.15605 (middleThreefoldExponent true α) H J B X left right := by
  let w : ℝ := 0.15605
  let ξ := 1-4*w
  have strict : jointThreshold 3 (pairedVolume 3 2 1 1 (3/5)) ((α+3/5*(5-2*α))/5) ξ
      (filtrationMean (pairedVolume 3 2 1) (3/5)) w (max (4*w) (1-ξ)) < middleThreefoldExponent true α := by
    simp only [ξ,sub_sub_cancel,max_self,middleThreefoldExponent,ite_true]
    apply lt_of_lt_of_le _ (le_max_right ..)
    exact lt_add_of_pos_right _ (by norm_num)
  filter_upwards [threefoldQuadraticWindowSection.{u} T θ model bound 5 3 (by decide) (by decide)
    α α ξ w (middleThreefoldExponent true α) H J B (by norm_num [ξ,w]) (by norm_num [ξ,w]) (by norm_num [w])
    hH hJ hB left right I axis 1 (by decide)] with m cut
  filter_upwards [cut] with X cutX F _ _ Z roots full d mixed bounded P sec
  exact cutX F Z roots full d mixed bounded P sec strict

end
end SquareFreeQuintic
