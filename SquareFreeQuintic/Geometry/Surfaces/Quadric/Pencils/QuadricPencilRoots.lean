/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- Cross ratio in the ordering used by the root comparisons. -/
def quadricRootCrossRatio (a b c d : ℂ) : ℂ := (a-b)*(c-d)/((a-c)*(b-d))

/-- The cross ratio of four consecutive roots in the
cyclic numbering of the five tangent centers. -/
def quadricCyclicRatio (θ : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  quadricRootCrossRatio (θ i) (θ (i+1)) (θ (i+2)) (θ (i+3))

private theorem pentagon (θ : Fin 5 → ℂ) (inj : Function.Injective θ) :
    quadricCyclicRatio θ 0 = (1-quadricCyclicRatio θ 4)*(1-quadricCyclicRatio θ 1) := by
  let a := θ 0
  let b := θ 1
  let c := θ 2
  let d := θ 3
  let e := θ 4
  change quadricRootCrossRatio a b c d = (1-quadricRootCrossRatio e a b c)*(1-quadricRootCrossRatio b c d e)
  have ac : a-c≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  have bd : b-d≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  have eb : e-b≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  have ce : c-e≠0 := sub_ne_zero.mpr (inj.ne (by decide))
  unfold quadricRootCrossRatio
  field_simp
  ring

private theorem reverseRatio (a b c d : ℂ) : quadricRootCrossRatio d c b a = quadricRootCrossRatio a b c d := by
  unfold quadricRootCrossRatio
  congr 1 <;> ring

/-- A Galois-stable pentagon of pairs forces the consecutive cross
ratios to vary. A constant ratio would solve x=(1-x)^2 and descend to ℚ. -/
theorem quadricCyclicRatioVariation (θ : Fin 5 → ℂ) (inj : Function.Injective θ)
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5), (∀ i, σ (θ i) = θ (π i)) ∧
      ∀ i, π (i+1) = π i+1 ∨ π (i+1) = π i-1) :
    ¬∀ i, quadricCyclicRatio θ i = quadricCyclicRatio θ 0 := by
  intro equal
  let x := quadricCyclicRatio θ 0
  have poly : x = (1-x)*(1-x) := by simpa only [equal 4,equal 1] using pentagon θ inj
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ x = x := by
    obtain ⟨π,act,edge⟩ := orbit σ
    have transport : σ x = quadricRootCrossRatio (θ (π 0)) (θ (π 1)) (θ (π 2)) (θ (π 3)) := by
      change σ (quadricRootCrossRatio (θ 0) (θ 1) (θ 2) (θ 3)) = _
      simp only [quadricRootCrossRatio,map_div₀,map_mul,map_sub,act]
    rw [transport]
    have e₁ : π 1 = π 0+1 ∨ π 1 = π 0-1 := edge 0
    have e₂ : π 2 = π 1+1 ∨ π 2 = π 1-1 := edge 1
    have e₃ : π 3 = π 2+1 ∨ π 3 = π 2-1 := edge 2
    have n₂ : π 2 ≠ π 0 := π.injective.ne (by decide)
    have n₃ : π 3 ≠ π 1 := π.injective.ne (by decide)
    rcases e₁ with plus | minus
    · have two : π 2 = π 1+1 := e₂.resolve_right (fun h => n₂ (by rw [h,plus,add_sub_cancel_right]))
      have three : π 3 = π 2+1 := e₃.resolve_right (fun h => n₃ (by rw [h,two,add_sub_cancel_right]))
      convert equal (π 0) using 1
      unfold quadricCyclicRatio
      rw [three,two,plus]
      generalize π 0 = j
      fin_cases j <;> rfl
    · have two : π 2 = π 1-1 := e₂.resolve_left (fun h => n₂ (by rw [h,minus,sub_add_cancel]))
      have three : π 3 = π 2-1 := e₃.resolve_left (fun h => n₃ (by rw [h,two,sub_add_cancel]))
      rw [reverseRatio (θ (π 3)) (θ (π 2)) (θ (π 1)) (θ (π 0))]
      convert equal (π 3) using 1
      unfold quadricCyclicRatio
      rw [three,two,minus]
      generalize π 0 = j
      fin_cases j <;> rfl
  let E := algebraicClosure ℚ ℂ
  let p : ℚ[X] := X^2-3*X+1
  have algebraic : x ∈ E := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨p,?_,?_⟩
    · intro zero
      have eq := congrArg (fun P : ℚ[X] => P.eval 0) zero
      norm_num [p] at eq
    · simp only [p,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,map_one]; linear_combination -poly
  let y : E := ⟨x,algebraic⟩
  have yr : y ∈ Set.range (algebraMap ℚ E) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro τ
    obtain ⟨σ,extensionEq⟩ := τ.exists_algEquiv_apply_algebraMap (Ω := ℂ)
    apply (algebraMap E ℂ).injective
    exact (extensionEq y).symm.trans (fixed σ)
  obtain ⟨q,hq⟩ := yr
  have castq : (q:ℂ) = x := congrArg (fun t : E => (t:ℂ)) hq
  rw [← castq] at poly
  have rational : q = (1-q)*(1-q) := by exact_mod_cast poly
  have square : IsSquare (5:ℚ) := ⟨2*q-3,by nlinarith⟩
  exact (by norm_num : ¬IsSquare (5:ℕ)) (Rat.isSquare_natCast_iff.mp square)

/-- The two local scale comparisons cannot hold at all five
centers. This excludes the g=10 pencil once the restrictions
of its sections furnish these nonzero constants. -/
theorem quadricTangentPencilObstruction (θ : Fin 5 → ℂ) (inj : Function.Injective θ)
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5), (∀ i, σ (θ i) = θ (π i)) ∧
      ∀ i, π (i+1) = π i+1 ∨ π (i+1) = π i-1)
    (c : Fin 5 → ℂ) (unit : ∀ i, c i ≠ 0) (A B : ℂ)
    (forward : ∀ i : Fin 5, c (i+2)/c (i+1) = A*(θ (i+1)-θ i)/(θ (i+2)-θ i))
    (backward : ∀ i : Fin 5, c (i+1)/c (i+2) = B*(θ (i+2)-θ (i+3))/(θ (i+1)-θ (i+3))) : False := by
  have eqn (i : Fin 5) : (A*B)*quadricCyclicRatio θ i = 1 := by
    have h := congrArg₂ (· * ·) (forward i) (backward i)
    have cancel : (c (i+2)/c (i+1))*(c (i+1)/c (i+2)) = 1 := by field_simp [unit]
    rw [cancel] at h
    rw [h]
    unfold quadricCyclicRatio quadricRootCrossRatio
    rw [show θ i-θ (i+1) = -(θ (i+1)-θ i) by ring,
        show θ i-θ (i+2) = -(θ (i+2)-θ i) by ring]
    simp only [div_eq_mul_inv,mul_inv_rev,neg_mul,inv_neg]; ring
  have nonzero : A*B ≠ 0 := by intro zero; simpa [zero] using eqn 0
  exact quadricCyclicRatioVariation θ inj orbit (fun i => mul_left_cancel₀ nonzero ((eqn i).trans (eqn 0).symm))

end
end SquareFreeQuintic
