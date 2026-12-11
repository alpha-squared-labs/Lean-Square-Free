/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingSeparation
import Mathlib.Tactic

/-! Affine parameters containing all five lines in each ruling. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ

/-- A binary vector in the affine chart with infinity in direction ((1,t)). -/
def quadricRulingParameter (t x : ℂ) : Fin 2 → ℂ := x • ![1,t] + ![0,1]

private theorem quadricRulingParameter_ne_zero (t x : ℂ) : quadricRulingParameter t x ≠ 0 := by
  intro zero
  have first := congrFun zero (0 : Fin 2)
  simp [quadricRulingParameter, Pi.add_apply] at first
  have second := congrFun zero (1 : Fin 2)
  simp [quadricRulingParameter, Pi.add_apply, first] at second

private theorem chooseRulingInfinity (A : Fin 5 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (live : ∀ i, A i ≠ 0) :
    ∃ t : ℂ, ∀ i, A i ![1,t] ≠ 0 := by
  let P (i : Fin 5) : Polynomial ℂ := Polynomial.C (A i ![1,0]) + Polynomial.C (A i ![0,1])*Polynomial.X
  have expression (v : Fin 2 → ℂ) : v = v 0 • ![1,0] + v 1 • ![0,1] := by
    funext i
    fin_cases i <;> simp [Pi.add_apply,smul_eq_mul]
  have nonzero (i : Fin 5) : P i ≠ 0 := by
    intro zero
    have a := congrArg (fun p : Polynomial ℂ => p.coeff 0) zero
    have b := congrArg (fun p : Polynomial ℂ => p.coeff 1) zero
    have ha : A i ![1,0] = 0 := by simpa [P,Polynomial.coeff_mul_X_zero] using a
    have hb : A i ![0,1] = 0 := by simpa [P,Polynomial.coeff_mul_X] using b
    apply live i
    apply LinearMap.ext
    intro v
    rw [expression v,map_add,map_smul,map_smul,ha,hb,smul_zero,smul_zero,add_zero,LinearMap.zero_apply]
  have value (i : Fin 5) (t : ℂ) : (P i).eval t = A i ![1,t] := by
    have arg : (![1,0] : Fin 2 → ℂ) + t • ![0,1] = ![1,t] := by
      funext k
      fin_cases k <;> simp [Pi.add_apply,smul_eq_mul]
    rw [← arg,map_add,map_smul,smul_eq_mul]
    change (Polynomial.C (A i ![1,0])+Polynomial.C (A i ![0,1])*Polynomial.X).eval t = _
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,
      mul_comm (A i ![0,1]) t]
  have nz : ∏ i, P i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => nonzero i)
  by_contra! h
  apply nz
  apply Polynomial.funext
  intro t
  obtain ⟨i,hi⟩ := h t
  rw [Polynomial.eval_zero]
  change (Polynomial.evalRingHom t) (∏ i, P i) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (mem_univ i) ((value i t).trans hi)

private theorem affineRulingEquation (a : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (t : ℂ) (live : a ![1,t] ≠ 0)
    (x : ℂ) : a (quadricRulingParameter t x) =
      a ![1,t] * (x - (-(a ![0,1]) / a ![1,t])) := by
  simp only [quadricRulingParameter,map_add,map_smul,smul_eq_mul,mul_sub,
    mul_div_cancel₀ _ live,sub_neg_eq_add,mul_comm]

/-- Choose one affine chart containing all members of both finite ruling
families. Each of the original five coordinates is then the product of its
two affine linear factors, and the roots in each family are distinct. -/
theorem quadricRulingAffineCoordinates {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (e : Equiv.Perm (Fin 5))
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (F : MvPolynomial (Fin 4) ℂ) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ z, Q z = aeval z F) (f : Q.IsometryEquiv quadricSegreForm)
    (A B : Fin 5 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (factorsLive : ∀ i, A i ≠ 0 ∧ B i ≠ 0)
    (factor : ∀ i x y, cubicCommonSpaceLift e c (f.symm (quadricSegreVector x y)) i = A i x * B i y) :
    ∃ (s t : ℂ) (u v k : Fin 5 → ℂ), Function.Injective u ∧ Function.Injective v ∧
      (∀ i, k i ≠ 0) ∧ ∀ i x y,
        cubicCommonSpaceLift e c (f.symm (quadricSegreVector
          (quadricRulingParameter s x) (quadricRulingParameter t y))) i = k i * (x-u i) * (y-v i) := by
  obtain ⟨s,hs⟩ := chooseRulingInfinity A (fun i => (factorsLive i).1)
  obtain ⟨t,ht⟩ := chooseRulingInfinity B (fun i => (factorsLive i).2)
  let u i := -(A i ![0,1]) / A i ![1,s]
  let v i := -(B i ![0,1]) / B i ![1,t]
  have separate (i j : Fin 5) (different : i ≠ j) (x : Fin 2 → ℂ) (nonzero : x ≠ 0) :=
    quadricRulingZerosSeparate D full degree e c live relation F hom kernel Q form f A B factor i j different x nonzero
  refine ⟨s,t,u,v,fun i => A i ![1,s]*B i ![1,t],?_,?_,fun i => mul_ne_zero (hs i) (ht i),fun i x y => ?_⟩
  · intro i j same
    by_contra apart
    let x := quadricRulingParameter s (u i)
    apply (separate i j apart x (quadricRulingParameter_ne_zero _ _)).1
    refine ⟨?_,?_⟩
    · simp [x,affineRulingEquation (A i) s (hs i),u]
    · simp [x,affineRulingEquation (A j) s (hs j),same,u]
  · intro i j same
    by_contra apart
    let y := quadricRulingParameter t (v i)
    apply (separate i j apart y (quadricRulingParameter_ne_zero _ _)).2
    refine ⟨?_,?_⟩
    · simp [y,affineRulingEquation (B i) t (ht i),v]
    · simp [y,affineRulingEquation (B j) t (ht j),same,v]
  · rw [factor,affineRulingEquation (A i) s (hs i),affineRulingEquation (B i) t (ht i)]
    change (A i ![1,s]*(x-u i))*(B i ![1,t]*(y-v i)) = _
    ring

end
end SquareFreeQuintic
