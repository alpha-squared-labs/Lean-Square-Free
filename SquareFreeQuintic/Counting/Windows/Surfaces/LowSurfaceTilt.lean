/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceProjectionBounds
public import SquareFreeQuintic.Counting.Windows.Budgets.LowWindowCertificate
public import SquareFreeQuintic.Counting.Windows.Budgets.MiddleModelComparison

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

private theorem modelCost (a b c : ℕ) (t x v : ℝ) (tp : t ≤ 1/2)
    (positive : 0 < mixedVolume 2 (middleModelDegree a b c) 1 t)
    (radical : v^2 ≤ mixedVolume 2 (middleModelDegree a b c) 1 t)
    (cap : ℝ) (cp : 0 ≤ cap)
    (affine : let U := leftWindowGridWeight x
      let V := leftWindowGridWeight (5-2*x)
      let vol := mixedVolume 2 (middleModelDegree a b c) 1 t
      (3/2)*(U+t*V-(2*U+V)*(t/3+middleFiltrationNumerator a b t/vol)) < cap*v) :
    middleTiltedCost a b c t x < cap := by
  let vol := mixedVolume 2 (middleModelDegree a b c) 1 t
  have rad : v ≤ Real.sqrt vol := by nlinarith [Real.sq_sqrt positive.le,Real.sqrt_nonneg vol,radical]
  rw [middleTiltedCost,shortLatticeThreshold,middleModelFiltrationMean _ _ _ _ tp
    (by simpa only [middleModelVolume,one_pow,mul_one] using positive.ne')]
  simp only [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr positive)).mpr
  have bound := affine.trans_le (mul_le_mul_of_nonneg_left rad cp)
  convert bound using 1; dsimp [vol,middleFiltrationNumerator]; rw [middleModelVolume]; ring

/-- The two lower bounds used at t=1/6. On each actual triple
we use the right endpoint. Only its mixed bound and the
cubic double-orbit conclusion enter as geometric hypotheses. -/
theorem lowHighSurfaceComparison {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F)
    {d : ℕ → ℕ} (full : fullProjections Z 2) (mixed : MixedDegrees Z 2 d) (high : 3 ≤ d 0)
    (cross : ∀ (I : Fin 3 ↪ Fin 5) (l s : ℕ) (P : BiPoly 3), sectionEquation Z I P l s →
      let k := Module.finrank (pairedField Z I) F
      2*(k*s)+k*l ≤ d 1)
    (doubleOrbit : d 0=3 → (∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection Z I P 2 1) → 8 ≤ d 1)
    (noDirect : ∀ (I : Fin 3 ↪ Fin 5) (s : ℕ), 0<s → s ≤ 2 → ∀ P, ¬birationalSection Z I P 1 s) :
    29/6 ≤ mixedVolume 2 (middleModelDegree (d 0) (d 1) (d 2)) 1 (1/6) ∧ 35 ≤ 10*d 0+d 1 := by
  have bounds : 174 ≤ 36*d 0+12*d 1+d 2 ∧ 35 ≤ 10*d 0+d 1 := by
    by_contra bad
    have exceptional (I : Fin 3 ↪ Fin 5) : d 0=3 ∧ 4 ≤ d 2 ∧ ∃ P, birationalSection Z I P 2 1 := by
      obtain ⟨finite,l,s,P,hl,hs,eqn⟩ := pairedSectionExists Z (Or.inl rfl) full I
      let k := Module.finrank (pairedField Z I) F
      have hk : 0<k := Module.finrank_pos
      have right := (surfaceProjectionIntersectionBounds Z I full mixed eqn).2.1
      have middle := cross I l s P eqn
      change 2*(k*l) ≤ d 2 at right
      change 2*(k*s)+k*l ≤ d 1 at middle
      have qp := Nat.mul_pos hk hs
      have up := Nat.mul_pos hk hl
      have qs := Nat.le_mul_of_pos_left s hk
      have qk := Nat.le_mul_of_pos_right k hs
      have two : 2 ≤ k*l := by
        by_contra! tiny
        obtain ⟨rank,rr⟩ := (mul_eq_one_iff_of_one_le hk hl).mp (show k*l=1 by omega)
        have bir := IntermediateField.finrank_eq_one_iff_eq_top.mp rank
        subst l
        have big : 3 ≤ s := by by_contra! small; exact noDirect I s hs (by omega) P ⟨eqn,bir⟩
        omega
      have rank : k=1 := by omega
      have eqL : l=2 := by
        have : k*l=2 := by omega
        simpa [rank] using this
      have eqS : s=1 := by omega
      subst l s
      exact ⟨by omega,by omega,P,eqn,IntermediateField.finrank_eq_one_iff_eq_top.mp rank⟩
    let I : Fin 3 ↪ Fin 5 := Fin.castLEEmb (by decide)
    have ⟨degree,right,_⟩ := exceptional I
    have height := doubleOrbit degree (fun J => (exceptional J).2.2)
    omega
  refine ⟨?_,bounds.2⟩
  have lower : (174:ℝ) ≤ 36*d 0+12*d 1+d 2 := by exact_mod_cast bounds.1
  norm_num [middleModelVolume]; linarith

/-- The three tilted comparisons, with the ray fixed by the geometric
case. The margin holds for every height and nonnegative layer. -/
theorem lowSurfaceTiltedBudgetAt (e h d : ℕ) (t x j : ℝ) (lo : 1 ≤ x) (hi : x ≤ 1.2501) (hj : 0 ≤ j)
    (geometry :
      (t=1/6 ∧ 29/6 ≤ mixedVolume 2 (middleModelDegree e h d) 1 (1/6) ∧ 35 ≤ 10*e+h) ∨
      (t=1/4 ∧ ((2 ≤ e ∧ ((10 ≤ h ∧ 4 ≤ d) ∨ (9 ≤ h ∧ 12 ≤ d) ∨ (8 ≤ h ∧ 20 ≤ d))) ∨
        (2 ≤ e ∧ 9 ≤ h ∧ 6 ≤ d)))) :
    shortLatticeThreshold 2 (middleModelDegree e h d) (leftWindowGridWeight x+j)
      (leftWindowGridWeight (5-2*x)+j) t+0.000001 ≤ lowWindowLayerExponents x j 1 := by
  let cap := 0.08385+((0.0854-0.08385)/(1.2501-1.16))*max (x-1.16) 0
  have cp : 0 ≤ cap-0.000001 := by dsimp [cap]; linarith [le_max_right (x-1.16) 0]
  have go (a b c : ℕ) (ht : 0 ≤ t) (half : t ≤ 1/2)
      (base : 9/4 ≤ mixedVolume 2 (middleModelDegree a b c) 1 t)
      (vol : mixedVolume 2 (middleModelDegree a b c) 1 t ≤ mixedVolume 2 (middleModelDegree e h d) 1 t)
      (num : middleFiltrationNumerator a b t ≤ middleFiltrationNumerator e h t)
      (margin : 0 ≤ middleModelDecreaseMargin a b c t x)
      (budget : middleTiltedCost a b c t x < cap-0.000001) :
      shortLatticeThreshold 2 (middleModelDegree e h d)
        (leftWindowGridWeight x+j) (leftWindowGridWeight (5-2*x)+j) t+0.000001 ≤ lowWindowLayerExponents x j 1 := by
    change _ ≤ cap+j
    linarith [middleModelShortBound e h d a b c t x j ht half hj base vol num margin]
  have compare (a b c : ℕ) (t v : ℝ) (type :
      (a=3 ∧ b=5 ∧ c=6 ∧ t=1/6 ∧ v=2.198) ∨
      (a=2 ∧ b=8 ∧ c=20 ∧ t=1/4 ∧ v=2.692) ∨
      (a=2 ∧ b=9 ∧ c=6 ∧ t=1/4 ∧ v=2.622)) :
      0 ≤ middleModelDecreaseMargin a b c t x ∧ middleTiltedCost a b c t x < cap-0.000001 := by
    constructor
    · rcases type with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> dsimp [middleModelDecreaseMargin,leftWindowGridWeight] <;> linarith
    · apply modelCost a b c t x v
      repeat' first | exact cp | (rcases type with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> (norm_num [middleModelVolume]; done))
      rcases type with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
        dsimp [cap,leftWindowGridWeight,middleFiltrationNumerator] <;> rw [middleModelVolume] <;>
        rcases le_total x 1.16 with side | side
      all_goals first
        | rw [max_eq_right (by linarith : x-1.16 ≤ 0)]; linarith
        | rw [max_eq_left (by linarith : 0 ≤ x-1.16)]; linarith
  rcases geometry with ⟨rfl,volume,degree⟩ | ⟨rfl,⟨he,types⟩ | ⟨he,hh,hd⟩⟩
  · obtain ⟨margin,budget⟩ := compare 3 5 6 (1/6) 2.198 (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
    apply go 3 5 6 (by norm_num) (by norm_num) (by norm_num [middleModelVolume]) _ _ margin budget
    · norm_num [middleModelVolume] at volume ⊢; linarith
    · have deg : (35:ℝ) ≤ 10*e+h := by exact_mod_cast degree
      dsimp [middleFiltrationNumerator]; linarith
  · obtain ⟨margin,budget⟩ := compare 2 8 20 (1/4) 2.692 (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))
    apply go 2 8 20 (by norm_num) (by norm_num) (by norm_num [middleModelVolume]) _ _ margin budget
    · have combined : 116 ≤ 16*e+8*h+d := by rcases types with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      have bound : (116:ℝ) ≤ 16*e+8*h+d := by exact_mod_cast combined
      norm_num [middleModelVolume]; linarith
    · have combined : 20 ≤ 6*e+h := by rcases types with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      have bound : (20:ℝ) ≤ 6*e+h := by exact_mod_cast combined
      norm_num [middleFiltrationNumerator]; linarith
  · obtain ⟨margin,budget⟩ := compare 2 9 6 (1/4) 2.622 (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩))
    apply go 2 9 6 (by norm_num) (by norm_num) (by norm_num [middleModelVolume]) _ _ margin budget
    all_goals
      norm_num [middleModelVolume,middleFiltrationNumerator]
      linarith [show (2:ℝ) ≤ e by exact_mod_cast he,show (9:ℝ) ≤ h by exact_mod_cast hh,show (6:ℝ) ≤ d by exact_mod_cast hd]

/-- The three tilted comparisons with the actual low-window B₂*.
The margin is uniform for all η in [1,1.2501] and all j≥0. -/
theorem lowSurfaceTiltedBudget (e h d : ℕ) (x j : ℝ) (lo : 1 ≤ x) (hi : x ≤ 1.2501) (hj : 0 ≤ j)
    (geometry :
      (29/6 ≤ mixedVolume 2 (middleModelDegree e h d) 1 (1/6) ∧ 35 ≤ 10*e+h) ∨
      (2 ≤ e ∧ ((10 ≤ h ∧ 4 ≤ d) ∨ (9 ≤ h ∧ 12 ≤ d) ∨ (8 ≤ h ∧ 20 ≤ d))) ∨ (2 ≤ e ∧ 9 ≤ h ∧ 6 ≤ d)) :
    ∃ t : ℝ, (t=1/6 ∨ t=1/4) ∧
      shortLatticeThreshold 2 (middleModelDegree e h d) (leftWindowGridWeight x+j)
        (leftWindowGridWeight (5-2*x)+j) t+0.000001 ≤ lowWindowLayerExponents x j 1 := by
  rcases geometry with sixth | quarter | quarter
  · exact ⟨1/6,Or.inl rfl,lowSurfaceTiltedBudgetAt e h d _ x j lo hi hj (Or.inl ⟨rfl,sixth⟩)⟩
  · exact ⟨1/4,Or.inr rfl,lowSurfaceTiltedBudgetAt e h d _ x j lo hi hj (Or.inr ⟨rfl,Or.inl quarter⟩)⟩
  · exact ⟨1/4,Or.inr rfl,lowSurfaceTiltedBudgetAt e h d _ x j lo hi hj (Or.inr ⟨rfl,Or.inr quarter⟩)⟩

/-- The tilted comparisons applied to the true degree function of a
surface, independently of its unused values at indices greater than two. -/
theorem lowSurfaceMixedThreshold (d : ℕ → ℕ) (η j : ℝ) (lo : 1 ≤ η) (hi : η ≤ 1.2501) (hj : 0 ≤ j)
    (geometry :
      (29/6 ≤ mixedVolume 2 d 1 (1/6) ∧ 35 ≤ 10*d 0+d 1) ∨
      (2 ≤ d 0 ∧ ((10 ≤ d 1 ∧ 4 ≤ d 2) ∨ (9 ≤ d 1 ∧ 12 ≤ d 2) ∨ (8 ≤ d 1 ∧ 20 ≤ d 2))) ∨
      (2 ≤ d 0 ∧ 9 ≤ d 1 ∧ 6 ≤ d 2)) :
    ∃ t : ℝ, (t=1/6 ∨ t=1/4) ∧ shortLatticeThreshold 2 d (leftWindowGridWeight η+j)
      (leftWindowGridWeight (5-2*η)+j) t+0.000001 ≤ lowWindowLayerExponents η j 1 := by
  have vol : mixedVolume 2 (middleModelDegree (d 0) (d 1) (d 2)) = mixedVolume 2 d := by
    funext a b; rw [middleModelVolume]; norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose]
  simpa only [shortLatticeThreshold,vol] using lowSurfaceTiltedBudget (d 0) (d 1) (d 2) η j lo hi hj
    (by simpa only [vol] using geometry)

end
end SquareFreeQuintic
