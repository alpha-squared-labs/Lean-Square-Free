/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeMovingHilbert
public import SquareFreeQuintic.Counting.Windows.Budgets.WindowParentRow
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonMixedDegree
public import SquareFreeQuintic.Counting.Windows.Surfaces.LowSurfaceTilt

/-! Finite menus and strict short-lattice budgets for moving surfaces. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped Topology NumberField
noncomputable section

/-- The geometric row supplies a positive integral ray at each allowed
height and layer. It is enough to find one at the limiting grid parameters. -/
def ShortLatticeSurfaceRowBudget (row : LowMiddleWindowRow) (d : ℕ → ℕ) : Prop :=
  ∀ η j : ℝ, windowParentRowContains row η → 0 ≤ j →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      shortLatticeThreshold 2 d (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j) ((b:ℝ)/a) <
        windowParentRowExponents row η j 1

private theorem middleSurfaceRationalRay (i : Fin 9) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (b:ℝ)/a = (middleWindowRows i).tSurface := by
  fin_cases i
  · exact ⟨5,1,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨40,9,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨40,9,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨200,49,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨50,13,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨250,69,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨100,29,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨3,1,by decide,by decide,by norm_num [middleWindowRows]⟩
  · exact ⟨8,3,by decide,by decide,by norm_num [middleWindowRows]⟩

/-- The strict margins use positive
integral rays in the two short blocks. -/
theorem shortLatticeSurfaceRowBudgetOfModels (row : LowMiddleWindowRow) (d : ℕ → ℕ)
    (low : row = .low →
      (29/6 ≤ mixedVolume 2 d 1 (1/6) ∧ 35 ≤ 10*d 0+d 1) ∨
      (2 ≤ d 0 ∧ ((10 ≤ d 1 ∧ 4 ≤ d 2) ∨ (9 ≤ d 1 ∧ 12 ≤ d 2) ∨ (8 ≤ d 1 ∧ 20 ≤ d 2))) ∨
      (2 ≤ d 0 ∧ 9 ≤ d 1 ∧ 6 ≤ d 2))
    (middle : row ≠ .low → middleSurfaceAlternatives (d 0) (d 1) (d 2)) :
    ShortLatticeSurfaceRowBudget row d := by
  intro η j window hj
  cases row with
  | low =>
    obtain ⟨t,rfl | rfl,h⟩ := lowSurfaceMixedThreshold d η j window.1 window.2 hj (low rfl)
    · refine ⟨6,1,by decide,by decide,?_⟩
      simp only [Nat.cast_ofNat,Nat.cast_one,windowParentRowExponents]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h
    · refine ⟨4,1,by decide,by decide,?_⟩
      simp only [Nat.cast_ofNat,Nat.cast_one,windowParentRowExponents]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h
  | middle i =>
    obtain ⟨t,ray,compare⟩ := middleSurfaceMixedThreshold d (middle (by intro h; cases h)) i η window.1 window.2
    have h := compare j hj
    rcases ray with rfl | rfl | rfl
    · obtain ⟨a,b,ap,bp,eqn⟩ := middleSurfaceRationalRay i
      refine ⟨a,b,ap,bp,?_⟩
      rw [eqn]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h
    · refine ⟨4,1,by decide,by decide,?_⟩
      simp only [Nat.cast_ofNat,Nat.cast_one,windowParentRowExponents]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h
    · refine ⟨3,1,by decide,by decide,?_⟩
      simp only [Nat.cast_ofNat,Nat.cast_one,windowParentRowExponents]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h

set_option maxHeartbeats 1000000 in
/-- For every full-projection surface with H² at least three, the
non-direct rows in both windows meet the actual short-lattice threshold. -/
theorem highSurfaceShortLatticeBudget {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (large : 3 ≤ d 0)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0 < s → s ≤ 3 → ∀ P, ¬birationalSection D I P 1 s)
    (row : LowMiddleWindowRow) :
    ShortLatticeSurfaceRowBudget row d := by
  apply shortLatticeSurfaceRowBudgetOfModels row d
  · intro _
    have vol : mixedVolume 2 (middleModelDegree (d 0) (d 1) (d 2)) = mixedVolume 2 d := by
      funext a b; rw [middleModelVolume]; norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]
    refine Or.inl (by
      rw [←vol]
      apply lowHighSurfaceComparison D full mixed large
      · intro I l s P cut
        exact surfaceProjectionMixedLower D I full mixed cut
      · intro three rows
        exact (cubicSpanWindowDualTrack D full mixed three (fun I => by
          obtain ⟨P,eqn,proper⟩ := rows I
          exact ⟨P,eqn,IntermediateField.finrank_eq_one_iff_eq_top.mpr proper⟩)).1
      · exact fun I s pos le P => noDirect I s pos (by omega) P)
  · intro _
    by_cases three : d 0 = 3
    · exact middleCubicSurfaceAlternatives D full mixed three noDirect
    · exact middleHighSurfaceAlternativesOfProjection D full mixed (by omega) noDirect

set_option maxHeartbeats 2100000 in
/-- A finite family of original column lists and a continuous strict budget
in a neighbourhood of the given height and layer. -/
theorem surfaceShortLatticeMenus {F : Type} [Field F] [Algebra ℂ F] (D : Branch F)
    (dim : Algebra.trdeg ℂ F = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (volume : 0 < mixedVolume 2 d 1 1)
    (row : LowMiddleWindowRow) (budget : ShortLatticeSurfaceRowBudget row d)
    (c : ℝ × ℝ) (mem : windowParentRowContains row c.1) (layer : 0 ≤ c.2) :
    ∃ (A B L : ℕ) (cutoff : ℝ → ℝ → ℝ) (menus : Finset (Fin L → ↥(filteredSectionMenu 5 A B))),
      0 < L ∧ Continuous (fun p : ℝ × ℝ => cutoff p.1 p.2) ∧
      cutoff c.1 c.2 < windowParentRowExponents row c.1 c.2 1 ∧
      (∀ e ∈ menus, ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 0 ≤ j →
        shortLatticeColumnExponent L A B (∑ i,((e i).val.1.val:ℝ))
          (leftWindowGridWeight η+j) (leftWindowGridWeight (5-2*η)+j)+δ ≤ cutoff η j*monomialWeight 2 L) ∧
      ∀ (K : Type) [Field K] [Algebra ℂ K] (B₀ : Branch K), Algebra.trdeg ℂ K = 2 → MixedDegrees B₀ 2 d →
        ∀ (M N : Matrix (Fin 5) (Fin 5) ℂ), IsUnit M.det → IsUnit N.det →
          ∃ e ∈ menus, LinearIndependent ℂ (fun j =>
            aeval (Sum.elim B₀.a B₀.b) (shortFilteredPolynomial 1 1 M N (e j).val)) := by
  classical
  obtain ⟨l,b,lp,bp',strict⟩ := budget c.1 c.2 mem layer
  let U (η j : ℝ) := leftWindowGridWeight η+j
  let V (η j : ℝ) := leftWindowGridWeight (5-2*η)+j
  let threshold (η j : ℝ) := windowParentRowExponents row η j 1
  have pos : 0 < mixedVolume 2 d 1 ((b:ℝ)/l) := mixedVolume_pos volume one_pos (by positivity)
  obtain ⟨n,L,O,lives,margin,select⟩ := (shortLatticeUniformSurfaceColumns D dim mixed
    l b lp bp' (U c.1 c.2) (V c.1 c.2) (threshold c.1 c.2) pos strict).exists
  let A := n*l
  let B := n*b
  let E (η j : ℝ) := shortLatticeColumnExponent L A B O (U η j) (V η j)
  let W : ℝ := monomialWeight 2 L
  have Wp : 0 < W := by
    have unit : IsUnit (1 : Matrix (Fin 5) (Fin 5) ℂ).det := by simp
    obtain ⟨e,hm,_,order⟩ := select F D dim mixed 1 1 unit unit
    have left : 2*O ≤ L*A := calc
      _ ≤ 2*(∑ i,(e i).1.val) := Nat.mul_le_mul_left _ order
      _ = ∑ i,2*(e i).1.val := mul_sum ..
      _ ≤ ∑ _i : Fin L,A := sum_le_sum (fun i _ => by have := (mem_filter.mp (hm i)).2.1; omega)
      _ = _ := by simp
    have right : O ≤ L*B := order.trans (calc
      _ ≤ ∑ _i : Fin L,B := sum_le_sum (fun i _ => by have := (mem_filter.mp (hm i)).2.2; omega)
      _ = _ := by simp)
    have rg := lowMiddleWindowRowRange row mem
    have un : 0 ≤ U c.1 c.2 := by dsimp [U,leftWindowGridWeight]; linarith [rg.1,layer]
    have vn : 0 ≤ V c.1 c.2 := by dsimp [V,leftWindowGridWeight]; linarith [rg.2,layer]
    have l' : (2:ℝ)*O ≤ (L:ℝ)*A := by exact_mod_cast left
    have r' : (O:ℝ) ≤ (L:ℝ)*B := by exact_mod_cast right
    have nonneg : 0 ≤ E c.1 c.2 := by
      dsimp only [E,shortLatticeColumnExponent]
      nlinarith only [mul_le_mul_of_nonneg_right l' un,mul_le_mul_of_nonneg_right r' vn]
    by_contra! falseWeight
    have zero : W = 0 := le_antisymm falseWeight (Nat.cast_nonneg _)
    change E c.1 c.2 < threshold c.1 c.2*W at margin
    rw [zero,mul_zero] at margin
    exact (not_lt_of_ge nonneg) margin
  let δ := (threshold c.1 c.2*W-E c.1 c.2)/2
  have δp : 0 < δ := half_pos (sub_pos.mpr margin)
  let cutoff (η j : ℝ) := (E η j+δ)/W
  have cutoffStrict : cutoff c.1 c.2 < threshold c.1 c.2 :=
    (div_lt_iff₀ Wp).mpr (by dsimp [δ]; linarith [show E c.1 c.2 < threshold c.1 c.2*W from margin])
  have continuous : Continuous (fun p : ℝ × ℝ => cutoff p.1 p.2) := by
    unfold cutoff E U V shortLatticeColumnExponent leftWindowGridWeight
    fun_prop
  let Tag := Fin L → ↥(filteredSectionMenu 5 A B)
  let rows (e : Tag) (i : Fin L) := (e i).val
  let menus : Finset Tag := univ.filter (fun e => O ≤ ∑ i,(rows e i).1.val)
  have menuBound (e : Tag) (he : e ∈ menus) : ∃ δ : ℝ, 0 < δ ∧ ∀ η j : ℝ, 0 ≤ j →
      shortLatticeColumnExponent L A B (∑ i,((rows e i).1.val:ℝ)) (U η j) (V η j)+δ ≤
        cutoff η j*monomialWeight 2 L := by
    refine ⟨δ,δp,fun η j hj => ?_⟩
    have h : (O:ℝ) ≤ ∑ i,((rows e i).1.val:ℝ) := by exact_mod_cast (mem_filter.mp he).2
    have pos : 0 ≤ 2*U η j+V η j := by dsimp [U,V,leftWindowGridWeight]; linarith
    rw [show cutoff η j*monomialWeight 2 L = E η j+δ by dsimp only [cutoff]; exact div_mul_cancel₀ _ Wp.ne']
    dsimp only [E,shortLatticeColumnExponent]
    linarith [mul_le_mul_of_nonneg_left h pos]
  refine ⟨A,B,L,cutoff,menus,lives,continuous,cutoffStrict,menuBound,?_⟩
  intro K _ _ B₀ dimB mixedB M N mUnit nUnit
  obtain ⟨e,hm,ind,order⟩ := select K B₀ dimB mixedB M N mUnit nUnit
  let entry : Tag := fun j => ⟨e j,hm j⟩
  exact ⟨entry,mem_filter.mpr ⟨mem_univ _,order⟩,ind⟩

end
end SquareFreeQuintic
