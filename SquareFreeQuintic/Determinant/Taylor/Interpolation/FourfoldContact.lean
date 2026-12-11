/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLayers

/-! The four-variable interpolation and time-layer weights. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

/-- The bounds for the pure, small mixed, and
general mixed bidegrees, at zero time tilt. -/
def fourfoldContactBound (l s : ℕ) : ℝ :=
  if l=0 ∨ s=0 then 0.15605*((l:ℝ)+s)
  else if l+s=2 then 3*0.15605
  else if l+s=3 then if l=2 then 1 else 5*0.15605
  else 2*0.15605*((l:ℝ)+2*s-1)

/-- Interpolation order for the layer whose residual bidegree is
(l−2k,s−k). Pure layers use the total residual degree. -/
def fourfoldLayerDegree (l s : ℕ) (k : WindowTimeOrder l s) : ℕ :=
  let a := l-2*k.val
  let b := s-k.val
  if a=0 ∨ b=0 then a+b
  else if l+s ≤ 3 then 2*(l+s)-1
  else 2*(a+b)+2*(min a b-1)

/-- The actual homogeneous Laurent layer can be interpolated in the four
variables left after the pivot is removed. -/
theorem fourfoldLayerInterpolation (l s : ℕ) (k : WindowTimeOrder l s) :
    Interpolates 4 (l-2*k.val) (s-k.val) (fourfoldLayerDegree l s k) := by
  let a := l-2*k.val
  let b := s-k.val
  have kd : k.val < min (l/2) s+1 := k.isLt
  change Interpolates 4 a b (fourfoldLayerDegree l s k)
  by_cases pure : a=0 ∨ b=0
  · rw [show fourfoldLayerDegree l s k = a+b from ite_eq_left pure]
    rcases pure with az | bz
    · rw [az,zero_add]
      exact (pureBoundaryUpper 4 0 b).2
    · rw [bz,add_zero]
      exact (pureBoundaryUpper 4 a 0).1
  by_cases small : l+s ≤ 3
  · have kl : 2*k.val ≤ l := by omega
    have ks : k.val ≤ s := by omega
    have az : 0 < a := Nat.pos_of_ne_zero (fun z => pure (Or.inl z))
    have bz : 0 < b := Nat.pos_of_ne_zero (fun z => pure (Or.inr z))
    have atZero : k.val=0 := by dsimp only [a,b] at az bz; omega
    have aEq : a=l := by simp [a,atZero]
    have bEq : b=s := by simp [b,atZero]
    have one : l=1 ∨ s=1 := by omega
    have degree : fourfoldLayerDegree l s k = 2*(l+s)-1 := by
      change (if a=0 ∨ b=0 then a+b else if l+s≤3 then _ else _) = _
      simp only [pure,ite_false,small,ite_true]
    rw [aEq,bEq,degree]
    rcases one with rfl | rfl
    · have d : 2*(1+s)-1=2*s+1 := by omega
      rw [d]
      exact (singleBoundaryUpper 4 1 s).1
    · have d : 2*(l+1)-1=2*l+1 := by omega
      rw [d]
      exact (singleBoundaryUpper 4 l 1).2
  · have degree : fourfoldLayerDegree l s k = 2*(a+b)+2*(min a b-1) := by
      change (if a=0 ∨ b=0 then a+b else if l+s≤3 then _ else _) = _
      simp only [pure,small,ite_false]; rfl
    rw [degree]
    exact (twoToFourInterpolation a b).2.2

/-- For w=0.15605, every positive time layer still satisfies the bound
for the original bidegree, including pure residual layers. -/
theorem fourfoldLayerWeight (l s : ℕ) (k : WindowTimeOrder l s) :
    (k.val:ℝ)+0.15605*(fourfoldLayerDegree l s k:ℝ) ≤ fourfoldContactBound l s := by
  let a := l-2*k.val
  let b := s-k.val
  have kd : k.val < min (l/2) s+1 := k.isLt
  have kl : 2*k.val ≤ l := by omega
  have ks : k.val ≤ s := by omega
  by_cases pure : l=0 ∨ s=0
  · have atZero : k.val=0 := by rcases pure with h | h <;> omega
    simp [fourfoldLayerDegree,fourfoldContactBound,atZero,pure,Nat.cast_add]
  by_cases small : l+s ≤ 3
  · have one : (l=1 ∧ s=1) ∨ (l=2 ∧ s=1) ∨ (l=1 ∧ s=2) := by omega
    rcases one with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have atZero : k.val=0 := by omega
      norm_num [fourfoldLayerDegree,fourfoldContactBound,atZero]
    · have layer : k.val=0 ∨ k.val=1 := by omega
      rcases layer with zero | one
      · norm_num [fourfoldLayerDegree,fourfoldContactBound,zero]
      · norm_num [fourfoldLayerDegree,fourfoldContactBound,one]
    · have atZero : k.val=0 := by omega
      norm_num [fourfoldLayerDegree,fourfoldContactBound,atZero]
  · have total : (4:ℝ) ≤ (l:ℝ)+s := by exact_mod_cast (show 4 ≤ l+s by omega)
    have right : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have kLeft : 2*(k.val:ℝ) ≤ l := by exact_mod_cast kl
    have kRight : (k.val:ℝ) ≤ s := by exact_mod_cast ks
    have eqn : fourfoldContactBound l s = 2*0.15605*((l:ℝ)+2*s-1) := by
      simp [fourfoldContactBound,pure,show l+s≠2 by omega,show l+s≠3 by omega]
    rw [eqn]
    by_cases rem : a=0 ∨ b=0
    · rw [show fourfoldLayerDegree l s k = a+b from ite_eq_left rem]
      have residual : ((a+b:ℕ):ℝ) = (l:ℝ)+s-3*(k.val:ℝ) := by
        dsimp only [a,b]
        push_cast [Nat.cast_sub kl,Nat.cast_sub ks]
        ring
      rw [residual]
      by_cases early : k.val ≤ 1
      · have le : (k.val:ℝ) ≤ 1 := by exact_mod_cast early
        linarith only [total,right,le]
      · have le : (2:ℝ) ≤ k.val := by exact_mod_cast (show 2 ≤ k.val by omega)
        linarith only [kLeft,kRight,le]
    · have degree : fourfoldLayerDegree l s k = 2*(a+b)+2*(min a b-1) := by
        change (if a=0 ∨ b=0 then a+b else if l+s≤3 then _ else _) = _
        simp only [rem,small,ite_false]; rfl
      rw [degree]
      have gap : 2*(a+b)+2*(min a b-1)+8*k.val ≤ 2*(l+2*s-1) := by
        have bm : min a b ≤ b := min_le_right _ _
        have az : a=l-2*k.val := rfl
        have bz : b=s-k.val := rfl
        omega
      have gapR : ((2*(a+b)+2*(min a b-1):ℕ):ℝ)+8*(k.val:ℝ) ≤ 2*((l:ℝ)+2*s-1) := by
        have cast : ((2*(a+b)+2*(min a b-1)+8*k.val:ℕ):ℝ) ≤ ((2*(l+2*s-1):ℕ):ℝ) := by
          exact_mod_cast gap
        push_cast [Nat.cast_sub (show 1≤l+2*s by omega)] at cast ⊢
        exact cast
      have scaled := mul_le_mul_of_nonneg_left gapR (by norm_num : (0:ℝ) ≤ 0.15605)
      linarith only [scaled,Nat.cast_nonneg (α := ℝ) k.val]

end
end SquareFreeQuintic
