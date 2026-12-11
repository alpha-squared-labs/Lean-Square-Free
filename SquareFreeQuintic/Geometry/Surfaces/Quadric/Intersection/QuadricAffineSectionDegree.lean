/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineBoxLift
public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionOpenDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCoordinateLayers
import Mathlib.Tactic

/-! The left Hilbert coefficient bounds the sum of the two affine degrees. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

set_option maxHeartbeats 1200000 in
private theorem affineBoxInSection {J : Ideal (BiPoly 5)} (φ : BiPoly 5 →ₐ[ℂ] A) (F : A)
    (basis : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))))
    (i : Fin 5) (contain : J ≤ (Ideal.span {F}).comap φ.toRingHom)
    (n b : ℕ) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let y := q (φ (X (.inr i)))
    Function.Injective (fun w : A ⧸ Ideal.span {F} => w*y^b) →
    (finrank ℂ ((quadricAffineBox n n).map q.toLinearMap):ℝ) ≤ conePieceDimension J (n,b) := by
  intro q y regular
  let W := coneQuotientPiece J ((n:ℤ),(b:ℤ))
  let T := A ⧸ Ideal.span {F}
  let U := (quadricAffineBox n n).map q.toLinearMap
  let m : T →ₗ[ℂ] T :=
    { toFun := fun w => w*y^b
      map_add' := fun w v => add_mul w v _
      map_smul' := fun c w => smul_mul_assoc c w _ }
  let g := Ideal.Quotient.liftₐ J (q.comp φ) (fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (contain hP))
  have inside : U.map m ≤ W.map g.toLinearMap := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Submodule.mem_map.mp hP
    obtain ⟨S,hS,hval⟩ := Submodule.mem_map.mp hQ
    obtain ⟨L,dL,evalL⟩ := Submodule.mem_map.mp (quadricAffineBoxLift φ basis n hS)
    let x : BiPoly 5 := X (.inr i)
    have dx : x ∈ coneDegreeSpace 5 (0,1) := isWeightedHomogeneous_X ℂ coneBlockWeight (.inr i)
    have degree : L*x^b ∈ coneDegreeSpace 5 (n,b) := by
      have yWeight (q : ℕ) : q • ((0:ℤ),(1:ℤ)) = (0,(q:ℤ)) := by
        induction q with
        | zero => rfl
        | succ q ih => rw [succ_nsmul,ih]; simp [Nat.cast_succ]
      have grade := dL.mul (dx.pow b)
      rw [yWeight] at grade
      simpa using grade
    let j := Ideal.Quotient.mkₐ ℂ J
    refine ⟨j (L*x^b), Submodule.mem_map_of_mem degree,?_⟩
    change q (φ (L*x^b)) = Q*y^b
    rw [map_mul,map_pow,map_mul,map_pow,show φ L=S from evalL,show q S=Q from hval]
  have h : finrank ℂ U ≤ finrank ℂ W := calc
    finrank ℂ U = finrank ℂ (U.map m) := (Submodule.equivMapOfInjective m regular U).finrank_eq
    _ ≤ finrank ℂ (W.map g.toLinearMap) := Submodule.finrank_mono inside
    _ ≤ finrank ℂ W := Submodule.finrank_map_le _ _
  change (finrank ℂ U:ℝ) ≤ (finrank ℂ W:ℝ)
  exact_mod_cast h

/-- A polynomial member realized on the actual paired section contributes
at least the sum of its separate degrees to the left Hilbert coefficient. -/
theorem quadricAffineSectionLeftDegree {J : Ideal (BiPoly 5)} {l r : ℕ} (linear : coneLinearHilbert J l r)
    (φ : BiPoly 5 →ₐ[ℂ] A) (F : A) (live : F ≠ 0)
    (basis : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))))
    (i : Fin 5) (contain : J ≤ (Ideal.span {F}).comap φ.toRingHom)
    (regular : ∀ b : ℕ,
      Function.Injective (fun w : A ⧸ Ideal.span {F} => w*(Ideal.Quotient.mk (Ideal.span {F}) (φ (X (.inr i))))^b)) :
    F.degreeOf 0+F.degreeOf 1 ≤ l := by
  let a := F.degreeOf 0
  let b := F.degreeOf 1
  let k := max a b
  apply linearHilbertLeftBound linear k (a+b)
  intro n t
  let n' := n+k
  have largeA : a ≤ n' := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have largeB : b ≤ n' := (le_max_right _ _).trans (Nat.le_add_left _ _)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let R := finrank ℂ ((quadricAffineBox n' n').map q.toLinearMap)
  have dim : R+(n'-a+1)*(n'-b+1)=(n'+1)*(n'+1) :=
    quadricAffineBoxQuotientRank F live n' n' largeA largeB
  have hdim := congrArg (fun x : ℕ => (x:ℝ)) dim
  push_cast [Nat.cast_sub largeA,Nat.cast_sub largeB] at hdim
  have nonnegative : 0 ≤ (a:ℝ)*((k:ℝ)-b) :=
    mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr (by exact_mod_cast le_max_right a b))
  have also : 0 ≤ (b:ℝ)*k := by positivity
  have lower : (a+b:ℝ)*(n+1) ≤ (R:ℝ) := by
    dsimp only [n'] at hdim
    push_cast at hdim
    nlinarith [nonnegative,also]
  have upper := affineBoxInSection φ F basis i contain n' t (regular t)
  simpa only [n',Nat.cast_add] using lower.trans upper

end
end SquareFreeQuintic
