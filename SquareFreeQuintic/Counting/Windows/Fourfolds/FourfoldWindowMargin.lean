/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldBudget
public import SquareFreeQuintic.Counting.Windows.Sections.FilteredWindowCut
public import SquareFreeQuintic.Determinant.Columns.MovingHilbert

/-! A common finite determinant margin at each fourfold bidegree. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset
open scoped Topology
noncomputable section
universe u

/-- The common Hilbert function at one bidegree of the extra equation. -/
def fourfoldHilbertCount (l s a b : ℕ) : ℕ :=
  ⌊coneCutDifference (coneBoxCount 4 a b) [(l,s),(2,1),(2,1),(2,1)] 0 0⌋₊

theorem fourfoldHilbertCount_branch {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    {l s : ℕ} {P : BiPoly 5} (eqn : sectionEquation Z (Function.Embedding.refl _) P l s) (a b : ℕ) :
    fourfoldHilbertCount l s a b = biHilbert Z.a Z.b a b := by
  rw [fourfoldHilbertCount,← fourfoldHilbertFunction Z eqn,Nat.floor_natCast]

/-- Four spatial variables at the grid weight and one time variable of weight one. -/
def fourfoldWeights (w : ℝ) : Option (Fin 4) → ℝ := Option.elim' (1-0) (fun _ => w)

/-- The spatial weights of the low and middle windows. -/
def fourfoldWindowWeights : Option (Fin 4) → ℝ := fourfoldWeights 0.15605

/-- On a fixed positive ray the same finite margin works for every branch
with the given equation bidegree. -/
theorem fourfoldWindowFiniteBudgetAt (l s : ℕ) (pos : 0 < l+s)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h w D ρ : ℝ) (wp : 0 < w) (dp : 0 < D)
    (strict : let t := (b:ℝ)/a
      jointThreshold 4 (fourfoldVolume l s 1 t) h 0 (filtrationMean (fourfoldVolume l s) t) w D < ρ) :
    ∀ᶠ m : ℕ in atTop, let L := fourfoldHilbertCount l s (m*a) (m*b)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F) (P : BiPoly 5),
      sectionEquation Z (Function.Embedding.refl _) P l s →
      (L:ℝ)*((m*a:ℕ):ℝ)*h-pairedWindowSaving 1 L 0 0 D (fourfoldWeights w)+δ ≤
        ρ*monomialWeight 4 L := by
  let S : Set (ℕ → ℕ → ℕ) := {H |
    (∀ a b, (H a b:ℝ) = coneCutDifference (coneBoxCount 4 a b) [(l,s),(2,1),(2,1),(2,1)] 0 0) ∧
    (∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b')}
  have realizes (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F) (P : BiPoly 5)
      (eqn : sectionEquation Z (Function.Embedding.refl _) P l s) : biHilbert Z.a Z.b ∈ S :=
    ⟨fourfoldHilbertFunction Z eqn,fun h g => branchBiHilbertMono Z h g⟩
  by_cases existsH : S.Nonempty
  · obtain ⟨H,inS⟩ := existsH
    have exactH : H = fourfoldHilbertCount l s := by
      funext a b
      rw [fourfoldHilbertCount,← inS.1,Nat.floor_natCast]
    let V := fourfoldVolume l s
    have vol : Continuous (fun p : ℝ × ℝ => V p.1 p.2) := by dsimp [V,fourfoldVolume]; fun_prop
    have hom (c a b : ℝ) : V (c*a) (c*b) = c^4*V a b := by dsimp [V,fourfoldVolume]; ring
    have positive {a b : ℝ} (ap : 0 < a) (bp : 0 < b) : 0 < V a b := by
      have p : (0:ℝ) < (l:ℝ)+s := by exact_mod_cast pos
      have ls : (0:ℝ) ≤ l := Nat.cast_nonneg _
      have rs : (0:ℝ) ≤ s := Nat.cast_nonneg _
      unfold V fourfoldVolume
      rcases lt_or_eq_of_le ls with lp | l0
      · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
      · have sp : (0:ℝ) < s := by linarith
        exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    have rays : MovingHilbertRays 4 V (fun _ => H) := by
      intro a b ha hb k hk
      have lim := (fourfoldDifferenceLimit l s a b ha hb).comp hk
      simpa only [inS.1,Function.comp_def,Nat.mul_comm a,Nat.mul_comm b,
        show Nat.factorial 4=24 from rfl,Nat.cast_ofNat] using lim
    have bound := movingJetCuttingMargin 4 (by decide) V rays (fun _ {_ _ _ _} => inS.2)
      vol hom positive a b ha hb h 0 w D ρ zero_lt_one wp dp strict
    filter_upwards [bound] with m finite
    let L := fourfoldHilbertCount l s (m*a) (m*b)
    let saving := pairedWindowSaving 1 L 0 0 D (fourfoldWeights w)
    let δ := ρ*monomialWeight 4 L-((L:ℝ)*((m*a:ℕ):ℝ)*h-saving)
    have scale := pairedWindowSavingBlocks (r := 4) 1 L 0 one_pos 0 D w wp zero_lt_one dp
    have finite : (L:ℝ)*((m*a:ℕ):ℝ)*h-saving < ρ*monomialWeight 4 L := by
      rw [exactH] at finite
      unfold hilbertJetBudget at finite
      dsimp only at finite scale
      simp only [Nat.cast_one,Nat.cast_zero,one_mul,sub_zero,zero_mul,zero_add] at scale
      have weights : fourfoldWeights w = Option.elim' 1 (fun _ => w) := by simp [fourfoldWeights]
      rw [← weights] at scale
      change saving = _ at scale
      rw [scale]
      simpa only [L,zero_mul,sub_zero,one_mul,mul_one] using finite
    refine ⟨δ,sub_pos.mpr finite,?_⟩
    intro F _ _ Z P eqn
    change (L:ℝ)*((m*a:ℕ):ℝ)*h-saving+δ ≤ ρ*monomialWeight 4 L
    dsimp only [δ]
    linarith
  · exact Eventually.of_forall fun _ => ⟨1,one_pos,fun F _ _ Z P eqn => (existsH ⟨_,realizes F Z P eqn⟩).elim⟩

/-- The half ray gives the original finite margin for the low and middle windows. -/
theorem fourfoldWindowFiniteBudget (l s : ℕ) (pos : 0 < l+s) :
    ∀ᶠ m : ℕ in atTop, let L := fourfoldHilbertCount l s (m*2) (m*1)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F) (P : BiPoly 5),
      sectionEquation Z (Function.Embedding.refl _) P l s →
      (L:ℝ)*m-pairedWindowSaving 1 L 0 0 (fourfoldContactBound l s) fourfoldWindowWeights+δ ≤
        0.061*monomialWeight 4 L := by
  obtain ⟨dp,strict⟩ := fourfoldWindowThreshold l s pos (filtrationMean (fourfoldVolume l s) (1/2))
  filter_upwards [fourfoldWindowFiniteBudgetAt.{u} l s pos 2 1 (by decide) (by decide) (1/2)
    0.15605 (fourfoldContactBound l s) 0.061 (by norm_num) dp (by simpa using strict)] with m finite
  obtain ⟨δ,gap,budget⟩ := finite
  refine ⟨δ,gap,fun F _ _ Z P eqn => ?_⟩
  have height : ((m*2:ℕ):ℝ)*(1/2) = m := by push_cast; ring
  simpa only [mul_assoc,height,fourfoldWindowWeights] using budget F Z P eqn

end
end SquareFreeQuintic
