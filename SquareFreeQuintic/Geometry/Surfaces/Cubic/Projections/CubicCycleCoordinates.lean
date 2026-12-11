/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicCycleCoefficients
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Changing from four selected coordinates of the cubic three-space to
the basis given by consecutive differences. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ

/-- The five coordinates of the normalized hyperplane in the basis
whose first four directions are the successive coordinate differences. -/
def cubicCycleDiff {R : Type*} [AddGroup R] (x : Fin 4 → R) : Fin 5 → R :=
  ![x 0, x 1 - x 0, x 2 - x 1, x 3 - x 2, -x 3]

/-- The first four partial sums of the coordinates in the normalized
hyperplane, inverse to `cubicCycleDiff`. -/
def cubicCyclePrefix {R : Type*} [AddGroup R] (x : Fin 5 → R) : Fin 4 → R :=
  ![x 0, x 0 + x 1, x 0 + x 1 + x 2, x 0 + x 1 + x 2 + x 3]

private theorem cubicCycleDiffSum {R : Type*} [AddCommGroup R] (x : Fin 4 → R) :
    (∑ i, cubicCycleDiff x i) = 0 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_four]
  simp [cubicCycleDiff]

private theorem cubicCyclePrefixDiff {R : Type*} [AddCommGroup R] (x : Fin 4 → R) :
    cubicCyclePrefix (cubicCycleDiff x) = x := by
  funext i
  fin_cases i <;> simp [cubicCyclePrefix, cubicCycleDiff]

theorem cubicCycleDiffPrefix {R : Type*} [AddCommGroup R] (x : Fin 5 → R)
    (sum : (∑ i, x i) = 0) : cubicCycleDiff (cubicCyclePrefix x) = x := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_four] at sum
  funext i
  fin_cases i <;> simp [cubicCyclePrefix, cubicCycleDiff]
  have last : -(x 0 + x 1 + x 2 + x 3) = x 4 :=
    neg_eq_iff_add_eq_zero.mpr sum
  simpa only [neg_add_rev] using last

theorem mapCubicCycleDiff {R S M : Type*} [AddGroup R] [AddGroup S]
    [FunLike M R S] [AddMonoidHomClass M R S] (f : M) (x : Fin 4 → R) (i : Fin 5) :
    f (cubicCycleDiff x i) = cubicCycleDiff (f ∘ x) i := by
  fin_cases i <;> simp [cubicCycleDiff]

private theorem mapCubicCyclePrefix {R S M : Type*} [AddGroup R] [AddGroup S]
    [FunLike M R S] [AddMonoidHomClass M R S] (f : M) (x : Fin 5 → R) (i : Fin 4) :
    f (cubicCyclePrefix x i) = cubicCyclePrefix (f ∘ x) i := by
  fin_cases i <;> simp [cubicCyclePrefix, map_add]

/-- The raw selected coordinates in the normalized difference basis. -/
def cubicCycleChart (c : Fin 5 → ℂ) (e : Fin 4 ↪ Fin 5) (j : Fin 4) : P₄ :=
  C ((c (e j))⁻¹) * cubicCycleDiff X (e j)

theorem cubicCycleChartHomogeneous (c : Fin 5 → ℂ) (e : Fin 4 ↪ Fin 5) (j : Fin 4) :
    (cubicCycleChart c e j).IsHomogeneous 1 := by
  rw [cubicCycleChart]
  apply IsHomogeneous.C_mul
  have var (i : Fin 4) : (X (R := ℂ) i).IsHomogeneous 1 := isHomogeneous_X _ i
  generalize e j = i
  fin_cases i
  · exact var 0
  · exact (var 1).sub (var 0)
  · exact (var 2).sub (var 1)
  · exact (var 3).sub (var 2)
  · exact (var 3).neg

private theorem cubicCycleOmitted (e : Fin 4 ↪ Fin 5) (q : Fin 5) (miss : q ∉ Set.range e) :
    insert q (univ.image e) = (univ : Finset (Fin 5)) := by
  classical
  apply Finset.eq_univ_of_card
  rw [card_insert_of_notMem (by simpa using miss), card_image_of_injective _ e.injective]
  decide

set_option maxHeartbeats 450000 in
theorem cubicCycleChartBijective (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (e : Fin 4 ↪ Fin 5) (q : Fin 5) (miss : q ∉ Set.range e) :
    Function.Bijective (aeval (cubicCycleChart c e) : P₄ →ₐ[ℂ] P₄) := by
  classical
  let A : P₄ →ₐ[ℂ] P₄ := aeval (cubicCycleChart c e)
  let fill (i : Fin 5) : P₄ := if h : i ∈ Set.range e then C (c i) * X (Classical.choose h)
    else -(∑ j, C (c (e j)) * X j)
  have fillAt (j : Fin 4) : fill (e j) = C (c (e j)) * X j := by
    have mem : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [fill]
    rw [dite_eq_left mem, e.injective (Classical.choose_spec mem)]
  have fillOmitted : fill q = -(∑ j, C (c (e j)) * X j) := by
    dsimp only [fill]
    rw [dite_eq_right miss]
  have cover := cubicCycleOmitted e q miss
  have fillSum : (∑ i, fill i) = 0 := by
    rw [← cover, sum_insert (by simpa using miss), sum_image e.injective.injOn, fillOmitted]
    simp only [fillAt, neg_add_cancel]
  let B : P₄ →ₐ[ℂ] P₄ := aeval (cubicCyclePrefix fill)
  have back (j : Fin 4) : B (X j) = cubicCyclePrefix fill j := aeval_X ..
  have forward (j : Fin 4) : A (X j) = cubicCycleChart c e j := aeval_X ..
  have D := cubicCycleDiffPrefix fill fillSum
  have BA : B.comp A = AlgHom.id ℂ P₄ := by
    apply algHom_ext
    intro j
    have eq : B ∘ (X : Fin 4 → P₄) = cubicCyclePrefix fill := _root_.funext back
    rw [AlgHom.comp_apply, forward, cubicCycleChart, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
      mapCubicCycleDiff, eq, D, fillAt, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (live _), map_one,
      one_mul, AlgHom.id_apply]
  have on (i : Fin 5) (outside : i ≠ q) : A (fill i) = cubicCycleDiff X i := by
    have mem : i ∈ insert q (univ.image e) := cover ▸ mem_univ i
    rw [mem_insert] at mem
    obtain ⟨j, _, rfl⟩ := mem_image.mp (mem.resolve_left outside)
    rw [fillAt, map_mul, aeval_C, MvPolynomial.algebraMap_eq, forward, cubicCycleChart,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (live _), map_one, one_mul]
  have onAll : A ∘ fill = cubicCycleDiff (X : Fin 4 → P₄) := by
    funext i
    by_cases eq : i = q
    · subst i
      have sumA : (∑ i, A (fill i)) = 0 := by rw [← map_sum, fillSum, map_zero]
      have sumD := cubicCycleDiffSum (X : Fin 4 → P₄)
      rw [← sum_erase_add _ _ (mem_univ q)] at sumA sumD
      have same : (∑ i ∈ univ.erase q, A (fill i)) =
          ∑ i ∈ univ.erase q, cubicCycleDiff (X : Fin 4 → P₄) i :=
        sum_congr rfl fun i mi => on i (ne_of_mem_erase mi)
      rw [same] at sumA
      exact add_left_cancel (sumA.trans sumD.symm)
    · exact on i eq
  have AB : A.comp B = AlgHom.id ℂ P₄ := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply, back, mapCubicCyclePrefix, onAll, cubicCyclePrefixDiff, AlgHom.id_apply]
  exact ⟨(AlgEquiv.ofAlgHom A B AB BA).injective, (AlgEquiv.ofAlgHom A B AB BA).surjective⟩

/-- The fifth edge closes the cycle, so its direction in the
difference basis is the negative sum of the first four directions. -/
def cubicCycleDirection (p : Fin 5) : Fin 4 → ℂ :=
  Fin.lastCases (fun _ => -1) (fun i => Pi.single i 1) p

private theorem cubicCycleDiffDirection (p i : Fin 5) :
    cubicCycleDiff (cubicCycleDirection p) i = if i = p then 1 else if i = p+1 then -1 else 0 := by
  refine Fin.lastCases ?_ (fun p => ?_) p
  · rw [show cubicCycleDirection (Fin.last 4) = (fun _ => (-1 : ℂ)) from Fin.lastCases_last]
    fin_cases i <;> norm_num [cubicCycleDiff]
  · rw [show cubicCycleDirection p.castSucc = (Pi.single p (1 : ℂ) : Fin 4 → ℂ) from
      Fin.lastCases_castSucc p]
    fin_cases p <;> fin_cases i <;> norm_num [cubicCycleDiff, Pi.single_apply]

private theorem cubicLineOfDegreeOf (F : P₄) (degree : F.degreeOf 0 ≤ 1)
    (z v : Fin 4 → ℂ) (constant : ∀ i, i ≠ 0 → v i = 0) :
    (aeval (fun i => Polynomial.C (z i) + Polynomial.C (v i)*Polynomial.X) F).natDegree ≤ 1 := by
  let A : P₄ →ₐ[ℂ] Polynomial ℂ :=
    aeval (fun i => Polynomial.C (z i) + Polynomial.C (v i)*Polynomial.X)
  have derivative (G : P₄) : (A G).derivative = v 0 • A (pderiv 0 G) := by
    change Polynomial.derivative (aeval (fun i => Polynomial.C (z i) +
      Polynomial.C (v i)*Polynomial.X) G) = _
    rw [derivative_aeval_C_add_C_mul_X]
    change A (∑ i, v i • pderiv i G) = _
    rw [sum_eq_single 0, map_smul]
    · intro i _ ne
      simp [constant i ne]
    · simp
  have zero : pderiv 0 (pderiv 0 F) = 0 :=
    iterate_pderiv_eq_zero_of_degreeOf_lt (degree.trans_lt (by decide : 1 < 2))
  have twice : (A F).derivative.derivative = 0 := by
    rw [derivative, Polynomial.derivative_smul, derivative, zero, map_zero, smul_zero, smul_zero]
  have d := Polynomial.derivative_eq_zero.mp twice
  rw [Polynomial.natDegree_derivative] at d
  change (A F).natDegree ≤ 1
  exact Nat.le_of_sub_eq_zero d

set_option maxHeartbeats 400000 in
theorem cubicCycleChartLine (c : Fin 5 → ℂ) (e : Fin 4 ↪ Fin 5) (p : Fin 5)
    (off : ∀ j : Fin 3, e j.succ ≠ p ∧ e j.succ ≠ p+1)
    (F : P₄) (degree : F.degreeOf 0 ≤ 1) (z : Fin 4 → ℂ) :
    (aeval (fun i => Polynomial.C (z i) + Polynomial.C (cubicCycleDirection p i)*Polynomial.X)
      (aeval (cubicCycleChart c e) F)).natDegree ≤ 1 := by
  let v := cubicCycleDirection p
  let A : P₄ →ₐ[ℂ] Polynomial ℂ :=
    aeval (fun i => Polynomial.C (z i) + Polynomial.C (v i)*Polynomial.X)
  let u (j : Fin 4) := (c (e j))⁻¹ * cubicCycleDiff z (e j)
  let w (j : Fin 4) := (c (e j))⁻¹ * cubicCycleDiff v (e j)
  have Acoord (i : Fin 5) :
      A (cubicCycleDiff X i) = Polynomial.C (cubicCycleDiff z i) +
        Polynomial.C (cubicCycleDiff v i)*Polynomial.X := by
    rw [mapCubicCycleDiff]
    fin_cases i <;> simp [cubicCycleDiff, A] <;> ring
  have const (j : Fin 4) (ne : j ≠ 0) : w j = 0 := by
    refine Fin.cases (fun bad => (bad rfl).elim) (fun i _ => ?_) j ne
    change (c (e i.succ))⁻¹ * cubicCycleDiff (cubicCycleDirection p) (e i.succ) = 0
    rw [cubicCycleDiffDirection, ite_eq_right (off i).1, ite_eq_right (off i).2, mul_zero]
  change (A (aeval (cubicCycleChart c e) F)).natDegree ≤ 1
  rw [comp_aeval_apply]
  have eq (j : Fin 4) : A (cubicCycleChart c e j) =
      Polynomial.C (u j) + Polynomial.C (w j)*Polynomial.X := by
    rw [cubicCycleChart, map_mul, aeval_C, Polynomial.algebraMap_apply, Acoord, mul_add]
    simp [u, w, map_mul, mul_assoc]
  simpa only [eq] using cubicLineOfDegreeOf F degree u w const

end
end SquareFreeQuintic
