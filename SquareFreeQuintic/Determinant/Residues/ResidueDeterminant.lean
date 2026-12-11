/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues
public import SquareFreeQuintic.Determinant.DeterminantMethod
public import Mathlib.NumberTheory.Padics.RingHoms
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueRelations
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.DeformedRoots

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

/-- Finite-precision implicit expansion at an actual centre of the good patch.
The shifted polynomial system uses `OAI.QuarticPowerFree.smooth_patch_polynomial_approx`
at a prescribed power of `q`. One truncation works for every solution
congruent to the centre. -/
theorem smoothResidueExpansion {R : Type*} [CommRing R] {r k : ℕ}
    (G : Fin k → MvPolynomial (Fin r ⊕ Fin k) R) (c : (Fin r ⊕ Fin k) → R)
    (root : ∀ j, eval c (G j) = 0)
    (unit : IsUnit (Matrix.of fun j i => eval c (pderiv (Sum.inr i) (G j))).det)
    (q : R) (m : ℕ) (P : MvPolynomial (Fin r ⊕ Fin k) R) :
    ∃ H : MvPolynomial (Fin r) R, ∀ w : (Fin r ⊕ Fin k) → R,
      (∀ i, q ∣ w i - c i) → (∀ j, eval w (G j) = 0) →
      q^m ∣ eval w P - eval (fun i => w (.inl i) - c (.inl i)) H := by
  let F := fun j => shiftVariables c (G j)
  have zero (j) : eval (fun _ => 0) (F j) = 0 := by simpa only [F,eval_shiftVariables,zero_add] using root j
  have jac : implicitJacobian F = Matrix.of (fun j i => eval c (pderiv (Sum.inr i) (G j))) := by
    ext j i
    simp only [implicitJacobian, Matrix.of_apply, F, pderiv_shiftVariables, eval_shiftVariables, zero_add]
  obtain ⟨Y,_,approx⟩ := smooth_patch_polynomial_approx F zero (jac ▸ unit) q m
  refine ⟨eval₂ C (Sum.elim X Y) (shiftVariables c P),fun w near onPatch => ?_⟩
  let x := fun i => w (.inl i)-c (.inl i)
  let y := fun i => w (.inr i)-c (.inr i)
  have ev (T : MvPolynomial (Fin r ⊕ Fin k) R) : eval (Sum.elim x y) (shiftVariables c T) = eval w T := by
    rw [eval_shiftVariables]
    congr 2
    funext i
    cases i <;> simp [x,y]
  have h := approx x y (fun i => near (.inl i)) (fun i => near (.inr i)) (fun j => (ev (G j)).trans (onPatch j))
  rw [← ev P, mv_eval_substitute]
  apply mv_eval_sub_dvd
  intro i
  cases i with
  | inl i => simp [x]
  | inr i => exact dvd_trans (pow_dvd_pow q (Nat.le_succ m)) (h i)

/-- A common smooth affine patch gives the whole local power. The
row multipliers allow the two pivot powers and both contents. -/
theorem smoothResidueDeterminant {R : Type*} [CommRing R] {r k ℓ : ℕ} (hr : 0 < r)
    (G : Fin k → MvPolynomial (Fin r ⊕ Fin k) R) (c : (Fin r ⊕ Fin k) → R)
    (root : ∀ j, eval c (G j) = 0)
    (unit : IsUnit (Matrix.of fun j i => eval c (pderiv (Sum.inr i) (G j))).det)
    (q : R) (w : Fin ℓ → (Fin r ⊕ Fin k) → R) (near : ∀ a i, q ∣ w a i - c i)
    (onPatch : ∀ a j, eval (w a) (G j) = 0) (P : Fin ℓ → MvPolynomial (Fin r ⊕ Fin k) R)
    (scale : Fin ℓ → R) :
    q^(monomialWeight r ℓ) ∣ (Matrix.of fun i j => scale i * eval (w i) (P j)).det := by
  choose H fits using fun j => smoothResidueExpansion G c root unit q (monomialWeight r ℓ) (P j)
  let A : Matrix (Fin ℓ) (Fin ℓ) R := Matrix.of fun i j => eval (w i) (P j)
  have d := localDeterminantDivisibility q r ℓ hr A (fun a i => w a (.inl i)-c (.inl i)) H
    (fun a i => near a (.inl i)) (fun i j => fits j (w i) (near i) (onPatch i))
  have eqn : (Matrix.of fun i j => scale i * eval (w i) (P j)) = Matrix.diagonal scale * A := by
    ext i j
    simp [A,Matrix.diagonal_mul]
  rw [eqn, Matrix.det_mul]
  exact dvd_mul_of_dvd_right d _

/-- Unit-axis affine ratios of a primitive block over ℤₚ. The four retained
coordinates use the same swap of the pivot as the real integral charts. -/
def padicGridRatios (p : ℕ) [Fact p.Prime] (v : PrimitiveGridBlock) (o : Fin 5) (i : Fin 4) : ℤ_[p] :=
  (v.val (Equiv.swap 0 o i.succ) : ℤ_[p]) * Ring.inverse (v.val o : ℤ_[p])

private theorem unitFromReduction {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} (nz : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact nz

theorem padicPivotUnit {p : ℕ} [Fact p.Prime] (v : PrimitiveGridBlock) (o : Fin 5)
    (axis : gridResidueVector p v o ≠ 0) : IsUnit (v.val o : ℤ_[p]) :=
  unitFromReduction (by simpa [gridResidueVector] using axis)

private theorem padicRatioReduction {p : ℕ} [Fact p.Prime] (v : PrimitiveGridBlock) (o : Fin 5)
    (axis : gridResidueVector p v o ≠ 0) (i : Fin 4) :
    PadicInt.toZMod (padicGridRatios p v o i) =
      gridResidueVector p v (Equiv.swap 0 o i.succ) / gridResidueVector p v o := by
  have u := padicPivotUnit v o axis
  simp [padicGridRatios, gridResidueVector, u.map_ringInverse PadicInt.toZMod, div_eq_mul_inv]

/-- In the primitive biprojective class the eight p-adic chart coordinates
are simultaneous lifts of the same eight residues. -/
theorem pairedPadicCongruence {p : ℕ} [hp : Fact p.Prime] (S : Finset ℕ) (mem : p ∈ S)
    (u v : PrimitiveGridBlock × PrimitiveGridBlock) (same : pairedResidueClass S u v) (a b : Fin 5)
    (left : gridResidueVector p u.1 a ≠ 0) (right : gridResidueVector p u.2 b ≠ 0) :
    ∀ i : Fin 4 ⊕ Fin 4, (p : ℤ_[p]) ∣
      Sum.elim (padicGridRatios p v.1 a) (padicGridRatios p v.2 b) i -
      Sum.elim (padicGridRatios p u.1 a) (padicGridRatios p u.2 b) i := by
  intro i
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub,sub_eq_zero]
  cases i with
  | inl i =>
    obtain ⟨axis,_,eqn⟩ := commonResiduePatch S u v same p mem a b left right
      (fun x _ => x (Equiv.swap 0 a i.succ))
    exact (padicRatioReduction _ _ axis _).trans (eqn.symm.trans (padicRatioReduction _ _ left _).symm)
  | inr i =>
    obtain ⟨_,axis,eqn⟩ := commonResiduePatch S u v same p mem a b left right
      (fun _ y => y (Equiv.swap 0 b i.succ))
    exact (padicRatioReduction _ _ axis _).trans (eqn.symm.trans (padicRatioReduction _ _ right _).symm)

/-- The eight affine coordinates, in the order of the chosen independent
coordinates and the columns of the dependent Jacobian minor. -/
def pairedPadicChart {p : ℕ} [Fact p.Prime] {r k : ℕ}
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (i : Fin r ⊕ Fin k) : ℤ_[p] :=
  Sum.elim (padicGridRatios p u.1 a) (padicGridRatios p u.2 b) (vars i)

/-- On a given good class. Equations are defined over ℤₚ; sections may have
coefficients in any target ring of ℤₚ, including finite quotients of rings
of algebraic integers. All hypotheses on the minor are at the centre. -/
theorem projectiveClassDeterminant {R : Type*} [CommRing R] {p r k ℓ : ℕ} [Fact p.Prime]
    (f : ℤ_[p] →+* R) (hr : 0 < r) (S : Finset ℕ) (mem : p ∈ S)
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (u : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock)
    (same : ∀ i, pairedResidueClass S u (pts i))
    (left : gridResidueVector p u.1 a ≠ 0) (right : gridResidueVector p u.2 b ≠ 0)
    (G : Fin k → MvPolynomial (Fin r ⊕ Fin k) ℤ_[p])
    (root : ∀ j, eval (pairedPadicChart vars a b u) (G j) = 0)
    (good : PadicInt.toZMod (Matrix.of fun j i =>
      eval (pairedPadicChart vars a b u) (pderiv (Sum.inr i) (G j))).det ≠ 0)
    (onPatch : ∀ i j, eval (pairedPadicChart vars a b (pts i)) (G j) = 0)
    (P : Fin ℓ → MvPolynomial (Fin r ⊕ Fin k) R) (scale : Fin ℓ → R) :
    (p : R)^(monomialWeight r ℓ) ∣ (Matrix.of fun i j =>
      scale i * eval (f ∘ pairedPadicChart vars a b (pts i)) (P j)).det := by
  let c := pairedPadicChart (p := p) vars a b u
  let w := fun i => pairedPadicChart (p := p) vars a b (pts i)
  let jac := Matrix.of fun j i => eval c (pderiv (Sum.inr i) (G j))
  apply smoothResidueDeterminant hr (fun j => map f (G j)) (f ∘ c) _ _ (p : R)
    (fun i => f ∘ w i) _ _ P scale
  · intro j
    exact (mv_eval_map_at f (G j) c).trans (by rw [root,map_zero])
  · have jacEq : (Matrix.of fun j i => eval (f ∘ c) (pderiv (Sum.inr i) (map f (G j)))) = jac.map f := by
      ext j i
      simp only [Matrix.of_apply,pderiv_map,Matrix.map_apply,jac]
      exact mv_eval_map_at f _ c
    rw [jacEq, show (jac.map f).det = f jac.det from (f.map_det jac).symm]
    exact (unitFromReduction good).map f
  · intro i j
    have h := f.map_dvd (pairedPadicCongruence S mem u (pts i) (same i) a b left right (vars j))
    change f (p : ℤ_[p]) ∣ f (w i j - c j) at h
    simpa only [map_natCast,map_sub,Function.comp_apply] using h
  · intro i j
    exact (mv_eval_map_at f (G j) (w i)).trans (by rw [onPatch,map_zero])

end
end SquareFreeQuintic
