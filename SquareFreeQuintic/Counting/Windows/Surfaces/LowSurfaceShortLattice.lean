/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate
import Mathlib.Tactic

/-! Finite-degree short-coordinate margins in the low surface window. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Matrix MvPolynomial
noncomputable section

private theorem lowSurfaceLayerMargin {ℓ A B : ℕ} (orders : ℝ)
    (positive : 0 < (monomialWeight 2 ℓ:ℝ))
    (endpoint : ∀ η ∈ ({1,1.16,1.2501} : Finset ℝ),
      shortLatticeColumnExponent ℓ A B orders (leftWindowGridWeight η) (leftWindowGridWeight (5-2*η)) ≤
        (lowWindowLayerExponents η 0 1-0.0000005)*monomialWeight 2 ℓ)
    (slope : shortLatticeColumnExponent ℓ A B orders 1 1 ≤ monomialWeight 2 ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 1 ≤ η → η ≤ 1.2501 → 0 ≤ j →
      shortLatticeColumnExponent ℓ A B orders (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤
        lowWindowLayerExponents η j 1*monomialWeight 2 ℓ := by
  let W : ℝ := monomialWeight 2 ℓ
  let δ : ℝ := 0.0000005*W
  let F (η : ℝ) := shortLatticeColumnExponent ℓ A B orders (leftWindowGridWeight η) (leftWindowGridWeight (5-2*η))
  let c : ℝ := (0.0854-0.08385)/(1.2501-1.16)
  let k : ℝ := (ℓ:ℝ)*((A:ℝ)-2*B)/5
  refine ⟨δ,mul_pos (by norm_num) positive,fun η j lo hi hj => ?_⟩
  have affine (x : ℝ) : F x=F 0+k*x := by dsimp [F,k,shortLatticeColumnExponent,leftWindowGridWeight]; ring
  have cap (x j : ℝ) : lowWindowLayerExponents x j 1 = 0.08385+c*max (x-1.16) 0+j := rfl
  have edge (x : ℝ) (mem : x∈({1,1.16,1.2501} : Finset ℝ)) : F x+δ ≤ (0.08385+c*max (x-1.16) 0)*W := by
    have h := endpoint x mem
    rw [cap,add_zero] at h
    change F x ≤ _ at h
    dsimp [δ,W]
    linarith only [h]
  have between (lo hi u v : ℝ) (hlo : lo ≤ η) (hhi : η ≤ hi)
      (base : F lo+δ ≤ (u+v*lo)*W) (top : F hi+δ ≤ (u+v*hi)*W) : F η+δ ≤ (u+v*η)*W := by
    rw [affine lo] at base
    rw [affine hi] at top
    rw [affine η]
    rcases le_total 0 (k-v*W) with h|h
    · nlinarith only [top,mul_le_mul_of_nonneg_left hhi h]
    · nlinarith only [base,mul_le_mul_of_nonpos_left hlo h]
  have height : F η+δ ≤ (0.08385+c*max (η-1.16) 0)*W := by
    have first := edge 1 (by simp)
    have pivot := edge 1.16 (by simp)
    have last := edge 1.2501 (by simp)
    rw [max_eq_right (by norm_num : (1:ℝ)-1.16 ≤ 0)] at first
    rw [sub_self,max_self] at pivot
    rw [max_eq_left (by norm_num : 0 ≤ (1.2501:ℝ)-1.16)] at last
    rcases le_total η 1.16 with low|high
    · rw [max_eq_right (sub_nonpos.mpr low)]
      simpa only [zero_mul,mul_zero,add_zero] using
        between 1 1.16 0.08385 0 lo low (by simpa using first) (by simpa using pivot)
    · rw [max_eq_left (sub_nonneg.mpr high)]
      have form (x : ℝ) : 0.08385+c*(x-1.16) = (0.08385-c*1.16)+c*x := by ring
      rw [form η]
      apply between 1.16 1.2501 _ _ high hi
      · rw [← form,sub_self]; exact pivot
      · rw [← form]; exact last
  have layer :
      shortLatticeColumnExponent ℓ A B orders (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j) =
        F η+j*shortLatticeColumnExponent ℓ A B orders 1 1 := by
    dsimp [F,shortLatticeColumnExponent]
    ring
  rw [layer,cap]
  linarith only [height,mul_le_mul_of_nonneg_left slope hj]

/-- A finite list for one of the positive slope short-coordinate
rows, with a fixed gap over the entire low height window. -/
structure LowSurfaceShortLatticeMenu (a : ℕ) where
  degree : ℕ
  count : ℕ
  positive : 0 < count
  columns : Fin count → FilteredSectionIndex 5 (degree*a) degree
  admissible : ∀ i, columns i ∈ filteredSectionMenu 5 (degree*a) degree
  margin : ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 1 ≤ η → η ≤ 1.2501 → 0 ≤ j →
    shortLatticeColumnExponent count (degree*a) degree (∑ i,((columns i).1.val:ℝ))
      (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤
      lowWindowLayerExponents η j 1*monomialWeight 2 count

/-- Select genuine short-coordinate columns with a strict, uniform
finite-degree margin on a fixed ray (a,1). Three heights and the common
height increment suffice for all low-window heights and layers. -/
theorem lowSurfaceShortLatticeMenus {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (a : ℕ) (ha : 0 < a)
    (positive : 0 < mixedVolume 2 d 1 (1/(a:ℝ))) (slope : shortLatticeThreshold 2 d 1 1 (1/(a:ℝ)) < 1)
    (budget : ∀ η : ℝ, 1 ≤ η → η ≤ 1.2501 →
      shortLatticeThreshold 2 d (leftWindowGridWeight η) (leftWindowGridWeight (5-2*η)) (1/(a:ℝ))+0.000001 ≤
        lowWindowLayerExponents η 0 1) :
    ∀ᶠ m : ℕ in atTop, ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ), IsUnit U.det → IsUnit V.det →
      ∃ E : LowSurfaceShortLatticeMenu a, E.degree=m ∧
        LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b) (shortFilteredPolynomial 1 1 U V (E.columns i))) := by
  classical
  let heights : Finset ℝ := {1,1.16,1.2501}
  have bounds (η : ℝ) (mem : η∈heights) : 1 ≤ η ∧ η ≤ 1.2501 := by
    simp only [heights,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> norm_num
  have each (η : ℝ) (mem : η∈heights) :=
    shortLatticeSurfaceMargin D mixed a 1 ha one_pos _ _ (lowWindowLayerExponents η 0 1-0.0000005)
      (by simpa only [Nat.cast_one] using positive)
      (by simpa only [Nat.cast_one] using
        (show shortLatticeThreshold 2 d (leftWindowGridWeight η) (leftWindowGridWeight (5-2*η)) (1/(a:ℝ)) <
          lowWindowLayerExponents η 0 1-0.0000005 from by linarith [budget η (bounds η mem).1 (bounds η mem).2]))
  have inc := shortLatticeSurfaceMargin D mixed a 1 ha one_pos 1 1 1
    (by simpa only [Nat.cast_one] using positive) (by simpa only [Nat.cast_one] using slope)
  filter_upwards [(eventually_all_finset heights).mpr each,inc] with m endpoints move U V hu hv
  let L := biHilbert D.a D.b (m*a) m
  obtain ⟨e,menu,ind,orders⟩ := shortLatticeFilteredBasis D U V hu hv (m*a) m
  simp only [Nat.mul_one,one_mul,← orders] at endpoints move
  have nonneg : 0 ≤ shortLatticeColumnExponent L (m*a) m (∑ i,((e i).1.val:ℝ)) 1 1 := by
    have bound : (3:ℝ)*(∑ i,((e i).1.val:ℝ)) ≤ (L:ℝ)*((m*a:ℕ)+m) := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _i : Fin L, (((m*a:ℕ):ℝ)+m) := by
          apply sum_le_sum
          intro i _
          obtain ⟨hLeft,hRight⟩ := (mem_filter.mp (menu i)).2
          exact_mod_cast (show 3*(e i).1.val ≤ m*a+m by omega)
        _ = _ := by simp [nsmul_eq_mul,mul_add]
    unfold shortLatticeColumnExponent
    linarith only [bound]
  have weight : 0 < (monomialWeight 2 L:ℝ) := nonneg.trans_lt move.2
  let E : LowSurfaceShortLatticeMenu a := ⟨m,L,move.1,e,menu,
    lowSurfaceLayerMargin _ weight (fun η h => (endpoints η h).2.le) move.2.le⟩
  exact ⟨E,rfl,ind⟩

end
end SquareFreeQuintic
