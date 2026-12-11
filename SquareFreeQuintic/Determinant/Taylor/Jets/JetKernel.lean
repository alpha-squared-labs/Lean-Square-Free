/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
@[expose] public section
open scoped BigOperators
namespace SquareFreeQuintic
noncomputable section
/-- Exponents shifted by two to index the two alternants. -/
def jetAlternantPowers (b : Bool) : Fin 4 → Fin 7 :=
  if b then ![0,2,3,5] else ![1,2,3,4]

def jetAlternantColumn (b : Bool) (σ : Equiv.Perm (Fin 4)) : jetColumns := by
  let vals := jetAlternantPowers b
  let high : Fin 4 → ℕ := if b then ![0,0,1,3] else ![1,0,1,2]
  let low : Fin 4 → ℕ := ![1,0,0,0]
  refine ⟨fun i => vals (σ i.succ), ?_⟩
  refine ⟨fun i => high (σ i.succ),fun i => low (σ i.succ),?_,?_,?_⟩
  · have hb : ∑ i, high i = 4 := by cases b <;> decide
    have hs := Equiv.sum_comp σ high
    rw [Fin.sum_univ_succ,hb] at hs
    dsimp only
    omega
  · have hb : ∑ i, low i = 1 := by decide
    have hs := Equiv.sum_comp σ low
    rw [Fin.sum_univ_succ,hb] at hs
    dsimp only
    omega
  · intro i
    have h : ∀ j : Fin 4, ((vals j).val : ℤ)-2 = (high j : ℤ)-2*(low j : ℤ) := by
      cases b <;> decide
    exact h (σ i.succ)

/-- Coefficients in the dehomogenized determinant expansion, with repetitions
summed in the actual Laurent column set. -/
def jetAlternantCoefficient (b : Bool) (v : jetColumns) : ℤ := by
  classical
  exact ∑ σ : Equiv.Perm (Fin 4), if jetAlternantColumn b σ = v then (Equiv.Perm.sign σ : ℤ) else 0

def jetTaylorEntry (u : Fin 3 → ℕ) (v : jetColumns) : ℤ :=
  ∏ i, Ring.choose (((v.val i).val : ℤ)-2) (u i)

private def alternantTaylor (b : Bool) (u : Fin 3 → ℕ) : ℤ :=
  (Matrix.of fun j i : Fin 4 => Ring.choose (((jetAlternantPowers b j).val : ℤ)-2)
    (Fin.cons (α := fun _ => ℕ) 0 u i)).det

private theorem alternantTaylor_eq (b : Bool) (u : Fin 3 → ℕ) :
    ∑ v : jetColumns, jetAlternantCoefficient b v * jetTaylorEntry u v = alternantTaylor b u := by
  classical
  simp only [jetAlternantCoefficient,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm,alternantTaylor,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fin.prod_univ_succ]
  simp [jetTaylorEntry,jetAlternantColumn,Units.smul_def]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem alternatingCheck (u : Fin 3 → ℕ) (h : ∑ i, u i ≤ 7) :
    alternantTaylor true u - 15 * alternantTaylor false u = 0 := by
  have bounded (i : Fin 3) : u i < 8 := (Finset.single_le_sum (f := u)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt (by omega)
  let v (i) : Fin 8 := ⟨u i,bounded i⟩
  have check : ∀ a b c : Fin 8,
      (if a.val+b.val+c.val ≤ 7 then
        alternantTaylor true ![a.val,b.val,c.val] - 15*alternantTaylor false ![a.val,b.val,c.val]
       else 0) = 0 := by
    simp only [alternantTaylor,Matrix.det_fin_four,Matrix.of_apply]
    decide +kernel
  have hs : u 0+u 1+u 2 ≤ 7 := by simpa [Fin.sum_univ_three] using h
  have he : ![u 0,u 1,u 2] = u := by ext i; fin_cases i <;> rfl
  simpa only [v,hs,ite_true,he] using check (v 0) (v 1) (v 2)

/-- The column coefficients are precisely those of the Laurent determinant
after setting the first homogeneous coordinate to one. -/
theorem jetAlternantExpansion (K : Type*) [Field K] (b : Bool) (x : Fin 3 → K) :
    jetAlternant (Fin.cons (α := fun _ => K) 1 x)
        (fun j => ((jetAlternantPowers b j).val : ℤ)-2) =
      ∑ v : jetColumns, (jetAlternantCoefficient b v : K) *
        ∏ i, x i ^ (((v.val i).val : ℤ)-2) := by
  classical
  rw [jetAlternant,← Matrix.det_transpose,Matrix.det_apply]
  simp only [jetAlternantCoefficient,Int.cast_sum,apply_ite (Int.cast : ℤ → K),
    Int.cast_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fin.prod_univ_succ]
  simp [jetAlternantColumn,Units.smul_def,Matrix.transpose_apply,Matrix.of_apply,zsmul_eq_mul]

def orderSevenExceptionalVector (v : jetColumns) : ℤ :=
  jetAlternantCoefficient true v - 15 * jetAlternantCoefficient false v

private theorem exceptionalTaylor (u : Fin 3 → ℕ) :
    ∑ v : jetColumns, orderSevenExceptionalVector v * jetTaylorEntry u v =
    alternantTaylor true u - 15 * alternantTaylor false u := by
  simp only [orderSevenExceptionalVector,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum,alternantTaylor_eq]

private theorem exceptionalEighth :
    ∑ v : jetColumns, orderSevenExceptionalVector v * jetTaylorEntry ![1,2,5] v = 3 := by
  rw [exceptionalTaylor]
  simp only [alternantTaylor,Matrix.det_fin_four,Matrix.of_apply]
  decide +kernel

/-- In characteristic zero the degree-seven kernel is exactly the line of
A − 15B. Its Taylor coefficient at (1,2,5) is 3, so it first appears at order eight. -/
theorem orderSevenExceptionalLine (K : Type*) [Field K] [CharZero K] :
    let A := orderSevenIntegerMatrix.map (Int.castRingHom K)
    let w : jetColumns → K := fun v => (orderSevenExceptionalVector v : K)
    w ≠ 0 ∧ LinearMap.ker A.mulVecLin = Submodule.span K {w} ∧
      (∑ v : jetColumns, w v * (jetTaylorEntry ![1,2,5] v : K)) = 3 := by
  classical
  intro A w
  have lift (u : Fin 3 → ℕ) : ∑ v : jetColumns, w v * (jetTaylorEntry u v : K) =
      ((∑ v : jetColumns, orderSevenExceptionalVector v * jetTaylorEntry u v : ℤ) : K) := by
    simp [w]
  have eighth : (∑ v : jetColumns, w v * (jetTaylorEntry ![1,2,5] v : K)) = 3 := by
    rw [lift,exceptionalEighth]; norm_num
  have hw : w ≠ 0 := by
    rintro hz
    simp [hz] at eighth
  have hker : w ∈ LinearMap.ker A.mulVecLin := by
    ext r
    change (∑ v : jetColumns, ((orderSevenIntegerMatrix r v : ℤ) : K)* w v) = 0
    let u (i) := (r.val i).val
    change (∑ v : jetColumns, (jetTaylorEntry u v : K)* w v) = 0
    simp_rw [mul_comm _ (w _)]
    rw [lift,exceptionalTaylor,alternatingCheck u r.property,Int.cast_zero]
  have hle := orderSevenKernelBound K
  have leker : Submodule.span K {w} ≤ LinearMap.ker A.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker)
  have hpos := Submodule.finrank_mono leker
  rw [finrank_span_singleton hw] at hpos
  change Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 at hle
  exact ⟨hw,eq_span_singleton_of_mem_of_finrank_eq_one
    (le_antisymm hle hpos) hker hw,eighth⟩

open Polynomial

/-- Clear only the pole in the first coordinate, keeping the other three
coordinates fixed. The resulting determinant is polynomial in x. -/
def jetAxisAlternant {K : Type*} [Field K] (b : Bool) (y : Fin 3 → K) : K[X] :=
  (Matrix.of fun i j : Fin 4 => Fin.cons (α := fun _ => K[X]) (X ^ (jetAlternantPowers b j).val)
    (fun k => C ((y k) ^ (((jetAlternantPowers b j).val : ℤ)-2))) i).det

theorem jetAxisAlternant_eval {K : Type*} [Field K] (b : Bool) (y : Fin 3 → K) {x : K}
    (hx : x ≠ 0) :
    (jetAxisAlternant b y).eval x = x^2 * jetAlternant (Fin.cons (α := fun _ => K) x y)
      (fun j => ((jetAlternantPowers b j).val : ℤ)-2) := by
  let M := Matrix.of fun i j : Fin 4 => (Fin.cons (α := fun _ => K) x y i) ^
    (((jetAlternantPowers b j).val : ℤ)-2)
  change (evalRingHom x) (Matrix.det _) = x^2 * M.det
  have hdet := Matrix.det_updateRow_smul M 0 (x^2) (M 0)
  rw [Matrix.updateRow_eq_self] at hdet
  rw [RingHom.map_det,← hdet]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Fin.cons_zero,
      coe_evalRingHom,eval_pow,eval_X,Matrix.updateRow_self,Pi.smul_apply,smul_eq_mul,M,Fin.cons_zero]
    rw [← zpow_natCast x 2,← zpow_add₀ hx]
    simp
  · rw [Matrix.updateRow_ne (i := 0) (Fin.succ_ne_zero k)]
    simp [M,RingHom.mapMatrix_apply]

/-- The order-two principal part at the first axis. The order-one pole
of B contributes zero after clearing x² and setting x to zero. -/
theorem exceptionalAxisResidue {K : Type*} [Field K] (y β : K) :
    ((jetAxisAlternant true ![y,1,β]) - 15 * (jetAxisAlternant false ![y,1,β])).eval 0 =
      (β-1)*(y-1)*(y-β)*(y+1+β) := by
  have second (a : K[X]) (f : Fin 3 → K[X]) :
      Fin.cons (α := fun _ => K[X]) a f (2 : Fin 4) = f 1 := rfl
  have third (a : K[X]) (f : Fin 3 → K[X]) :
      Fin.cons (α := fun _ => K[X]) a f (3 : Fin 4) = f 2 := rfl
  simp [jetAxisAlternant,Matrix.det_fin_four,jetAlternantPowers,Fin.cons_one,second,third]
  ring

/-- All five exclusions for the auxiliary direction in the first Newton
chart. The derivative test gives three distinct nonzero simple roots. -/
theorem exceptionalAxisSimpleRoots {β : ℂ}
    (hβ : β ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1 ∧ β ≠ -2 ∧ 2*β ≠ -1) :
    let P := C (β-1) * (X-1) * (X-C β) * (X+C (1+β))
    ∀ y : ℂ, P.eval y = 0 ↔ (y = 1 ∨ y = β ∨ y = -1-β) ∧ y ≠ 0 ∧ P.derivative.eval y ≠ 0 := by
  intro P y
  have h01 : β-1 ≠ 0 := sub_ne_zero.mpr hβ.2.1
  have h02 : 2+β ≠ 0 := fun hh => hβ.2.2.2.1 (by linear_combination hh)
  have h03 : 1+2*β ≠ 0 := fun hh => hβ.2.2.2.2 (by linear_combination hh)
  have hroots : P.eval y = 0 ↔ y = 1 ∨ y = β ∨ y = -1-β := by
    simp only [P,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,mul_eq_zero,h01,false_or,sub_eq_zero]
    constructor
    · rintro ((h|h)|h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by linear_combination h))
    · rintro (rfl|rfl|rfl) <;> simp
  refine ⟨fun h => ⟨hroots.mp h,?_,?_⟩,fun h => hroots.mpr h.1⟩
  · rcases hroots.mp h with rfl|rfl|rfl
    · exact one_ne_zero
    · exact hβ.1
    · intro zero
      exact hβ.2.2.1 (by linear_combination -zero)
  · have deriv : P.derivative.eval y =
        (β-1)*((y-β)*(y+1+β) + (y-1)*(y+1+β) + (y-1)*(y-β)) := by
      simp [P,derivative_mul,derivative_sub,derivative_add]
      ring
    rw [deriv]
    apply mul_ne_zero h01
    rcases hroots.mp h with rfl|rfl|rfl
    · convert mul_ne_zero (sub_ne_zero.mpr hβ.2.1.symm) h02 using 1
      ring
    · convert mul_ne_zero h01 h03 using 1
      ring
    · convert mul_ne_zero (neg_ne_zero.mpr h02) (neg_ne_zero.mpr h03) using 1
      ring


end
end SquareFreeQuintic
