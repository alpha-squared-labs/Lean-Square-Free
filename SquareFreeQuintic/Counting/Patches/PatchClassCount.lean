/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueBounds

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
open scoped Classical
noncomputable section

def pairedResidueLabel (p : ℕ) [Fact p.Prime] (u : PrimitiveGridBlock × PrimitiveGridBlock) :=
  (gridProjectiveResidue p u.1, gridProjectiveResidue p u.2)

/-- The bad-prime cost in the biprojective ambient space, counting distinct
classes with the two projective scales already divided out. -/
theorem ambientPatchClassCount (p : ℕ) [hp : Fact p.Prime] (s : Finset (PrimitiveGridBlock × PrimitiveGridBlock)) :
    (s.image (pairedResidueLabel p)).card ≤ (∑ i ∈ range 5, p^i)^2 ∧
    (∑ i ∈ range 5, p^i)^2 ≤ 25*p^8 := by
  classical
  let V := Projectivization (ZMod p) (Fin 5 → ZMod p)
  let _ := Fintype.ofFinite V
  have count : Nat.card V = ∑ i ∈ range 5, p^i := by
    simpa [V,Nat.card_eq_fintype_card] using
      Projectivization.card_of_finrank (ZMod p) (Fin 5 → ZMod p) (n := 5) (by simp)
  constructor
  · calc
      _ ≤ Fintype.card (V × V) := card_le_univ _
      _ = _ := by rw [← Nat.card_eq_fintype_card, Nat.card_prod,count,pow_two]
  · have bound : (∑ i ∈ range 5, p^i) ≤ 5*p^4 := calc
      _ ≤ ∑ _i ∈ range 5, p^4 := sum_le_sum fun i hi =>
        Nat.pow_le_pow_right hp.out.pos (by have := mem_range.mp hi; omega)
      _ = _ := by simp
    calc
      _ ≤ (5*p^4)^2 := Nat.pow_le_pow_left bound _
      _ = _ := by ring

def residuePatchChart {r k : ℕ} (p : ℕ) [Fact p.Prime] (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4))
    (a b : Fin 5) (u : PrimitiveGridBlock × PrimitiveGridBlock) (j : Fin r ⊕ Fin k) : ZMod p :=
  Sum.elim (fun i => gridResidueVector p u.1 (Equiv.swap 0 a i.succ) / gridResidueVector p u.1 a)
    (fun i => gridResidueVector p u.2 (Equiv.swap 0 b i.succ) / gridResidueVector p u.2 b) (vars j)

private theorem residueFromRatios (p : ℕ) [Fact p.Prime] (v w : PrimitiveGridBlock) (a : Fin 5)
    (va : gridResidueVector p v a ≠ 0) (wa : gridResidueVector p w a ≠ 0)
    (ratios : ∀ i : Fin 4, gridResidueVector p v (Equiv.swap 0 a i.succ) / gridResidueVector p v a =
      gridResidueVector p w (Equiv.swap 0 a i.succ) / gridResidueVector p w a) :
    gridProjectiveResidue p v = gridProjectiveResidue p w := by
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr
  refine ⟨gridResidueVector p v a / gridResidueVector p w a,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (Equiv.swap 0 a).surjective i
  change _ / _ * _ = _
  cases j using Fin.cases with
  | zero => simp [wa]
  | succ j =>
    have h := (div_eq_div_iff va wa).mp (ratios j)
    field_simp
    linear_combination -h

/-- The good-prime cost on a unit-axis chart of dimension r. The degree
and the Jacobian minor are checked for the actual reduced patch equations. -/
theorem smoothPatchClassCount {r k : ℕ} (p : ℕ) [Fact p.Prime] (s : Finset (PrimitiveGridBlock × PrimitiveGridBlock))
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (axes : ∀ u ∈ s, gridResidueVector p u.1 a ≠ 0 ∧ gridResidueVector p u.2 b ≠ 0)
    (D : ℕ) (G : Fin k → MvPolynomial (Fin r ⊕ Fin k) (ZMod p)) (deg : ∀ j, (G j).totalDegree ≤ D)
    (root : ∀ u ∈ s, ∀ j, eval (residuePatchChart p vars a b u) (G j) = 0)
    (good : ∀ u ∈ s, (Matrix.of fun j i =>
      eval (residuePatchChart p vars a b u) (pderiv (Sum.inr i) (G j))).det ≠ 0) :
    (s.image (pairedResidueLabel p)).card ≤ p^r * (D+1)^k := by
  classical
  let labels := s.image (pairedResidueLabel p)
  have repr (l : ↥labels) : ∃ u ∈ s, pairedResidueLabel p u = l.val := mem_image.mp l.property
  choose point mem eqn using repr
  let z := fun l => residuePatchChart p vars a b (point l)
  have inj : Function.Injective z := by
    intro v w same
    apply Subtype.ext
    rw [← eqn v,← eqn w]
    apply Prod.ext
    · apply residueFromRatios p _ _ a (axes _ (mem v)).1 (axes _ (mem w)).1
      intro i
      simpa [z,residuePatchChart] using congrFun same (vars.symm (.inl i))
    · apply residueFromRatios p _ _ b (axes _ (mem v)).2 (axes _ (mem w)).2
      intro i
      simpa [z,residuePatchChart] using congrFun same (vars.symm (.inr i))
  simpa [labels] using card_smooth_patch D G deg z inj (fun v => root _ (mem v)) (fun v => good _ (mem v))

end
end SquareFreeQuintic
