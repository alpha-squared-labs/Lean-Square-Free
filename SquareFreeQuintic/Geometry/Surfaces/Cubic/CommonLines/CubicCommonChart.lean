/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonResidual
import Mathlib.Tactic

/-! Recovering the actual left image from a principal equation in four coordinates. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "P₅" => MvPolynomial (Fin 5) ℂ

/-- Recover the omitted coordinate from the linear relation of the spanning three-space. -/
def cubicCommonSpaceLift {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 4 → R) : Fin 5 → R :=
  let a := algebraMap ℂ R
  (![z 0,z 1,z 2,-(a (c (e 3))⁻¹ *
    (a (c (e 0))*z 0+a (c (e 1))*z 1+a (c (e 2))*z 2+a (c (e 4))*z 3)),z 3] :
      Fin 5 → R) ∘ e.symm

theorem cubicCommonSpaceLiftProjection {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 4 → R) :
    cubicCommonSpaceLift e c z ∘ cubicCommonPlaneCoordinates e = z := by
  funext j
  fin_cases j
  · change cubicCommonSpaceLift e c z (e 0) = z 0
    simp [cubicCommonSpaceLift]
  · change cubicCommonSpaceLift e c z (e 1) = z 1
    simp [cubicCommonSpaceLift]
  · change cubicCommonSpaceLift e c z (e 2) = z 2
    simp [cubicCommonSpaceLift]
  · change cubicCommonSpaceLift e c z (e 4) = z 3
    simp [cubicCommonSpaceLift]

theorem cubicCommonSpaceLiftRelation {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0) (z : Fin 4 → R) :
    ∑ k, algebraMap ℂ R (c k) * cubicCommonSpaceLift e c z k = 0 := by
  let a := algebraMap ℂ R
  have unit : a (c (e 3)) * a (c (e 3))⁻¹ = 1 := by
    rw [←map_mul,mul_inv_cancel₀ live,map_one]
  rw [← Equiv.sum_comp e (fun k => a (c k)*cubicCommonSpaceLift e c z k),
    Fin.sum_univ_castSucc,Fin.sum_univ_four]
  change a (c (e 0))*cubicCommonSpaceLift e c z (e 0) +
    a (c (e 1))*cubicCommonSpaceLift e c z (e 1) +
    a (c (e 2))*cubicCommonSpaceLift e c z (e 2) +
    a (c (e 3))*cubicCommonSpaceLift e c z (e 3) +
    a (c (e 4))*cubicCommonSpaceLift e c z (e 4) = 0
  simp only [cubicCommonSpaceLift,Function.comp_apply,Equiv.symm_apply_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  change a (c (e 0))*z 0+a (c (e 1))*z 1+a (c (e 2))*z 2+
    a (c (e 3)) * -(a (c (e 3))⁻¹ *
      (a (c (e 0))*z 0+a (c (e 1))*z 1+a (c (e 2))*z 2+a (c (e 4))*z 3))+
    a (c (e 4))*z 3 = 0
  rw [mul_neg,←mul_assoc,unit,one_mul]
  ring

theorem cubicCommonSpaceLiftReconstruct {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0) (w : Fin 5 → R)
    (relation : ∑ k, algebraMap ℂ R (c k)*w k = 0) :
    cubicCommonSpaceLift e c (w ∘ cubicCommonPlaneCoordinates e) = w := by
  let a := algebraMap ℂ R
  have eq := relation
  rw [← Equiv.sum_comp e (fun k => a (c k)*w k), Fin.sum_univ_castSucc,Fin.sum_univ_four] at eq
  change a (c (e 0))*w (e 0)+a (c (e 1))*w (e 1)+a (c (e 2))*w (e 2)+
    a (c (e 3))*w (e 3)+a (c (e 4))*w (e 4) = 0 at eq
  have solved : a (c (e 3))*w (e 3) =
      -(a (c (e 0))*w (e 0)+a (c (e 1))*w (e 1)+a (c (e 2))*w (e 2)+a (c (e 4))*w (e 4)) := by
    linear_combination eq
  have unit : a (c (e 3))⁻¹ * a (c (e 3)) = 1 := by
    rw [←map_mul,inv_mul_cancel₀ live,map_one]
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  fin_cases j
  · simp [cubicCommonSpaceLift,show cubicCommonPlaneCoordinates e 0 = e 0 from rfl]
  · simp [cubicCommonSpaceLift,show cubicCommonPlaneCoordinates e 1 = e 1 from rfl]
  · simp [cubicCommonSpaceLift,show cubicCommonPlaneCoordinates e 2 = e 2 from rfl]
  · simp only [cubicCommonSpaceLift,Function.comp_apply,Equiv.symm_apply_apply]
    change -(a (c (e 3))⁻¹ *
      (a (c (e 0))*w (e 0)+a (c (e 1))*w (e 1)+a (c (e 2))*w (e 2)+a (c (e 4))*w (e 4))) = _
    rw [←mul_neg,←solved,←mul_assoc,unit,one_mul]
    rfl
  · simp [cubicCommonSpaceLift,show cubicCommonPlaneCoordinates e 3 = e 4 from rfl]

theorem cubicCommonSpaceLiftMap {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (z : Fin 4 → R) :
    f ∘ cubicCommonSpaceLift e c z = cubicCommonSpaceLift e c (f ∘ z) := by
  funext k
  obtain ⟨j,rfl⟩ := e.surjective k
  fin_cases j <;> simp [cubicCommonSpaceLift]

theorem cubicCommonPlaneLiftReconstruct (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : c (e 3) ≠ 0) (w : Fin 5 → ℂ) (w0 : w (e 0) = 0) (relation : ∑ k, c k*w k = 0) :
    cubicCommonPlaneLift e c ![w (e 1),w (e 2),w (e 4)] = w := by
  have coordinates : w ∘ cubicCommonPlaneCoordinates e =
      (![0,w (e 1),w (e 2),w (e 4)] : Fin 4 → ℂ) := by
    funext j
    fin_cases j
    · exact w0
    · rfl
    · rfl
    · rfl
  calc
    cubicCommonPlaneLift e c ![w (e 1),w (e 2),w (e 4)] =
        cubicCommonSpaceLift e c ![0,w (e 1),w (e 2),w (e 4)] := by
      funext k
      obtain ⟨j,rfl⟩ := e.surjective k
      fin_cases j <;>
        simp [cubicCommonSpaceLift,cubicCommonPlaneLift,div_eq_mul_inv,mul_comm]; ring
    _ = w := coordinates ▸ cubicCommonSpaceLiftReconstruct e c live w (by simpa using relation)

private theorem liftHomogeneous (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (j : Fin 5) :
    (cubicCommonSpaceLift e c (X : Fin 4 → P₄) (e j)).IsHomogeneous 1 := by
  fin_cases j
  · simpa [cubicCommonSpaceLift] using isHomogeneous_X (R := ℂ) (0 : Fin 4)
  · simpa [cubicCommonSpaceLift] using isHomogeneous_X (R := ℂ) (1 : Fin 4)
  · simpa [cubicCommonSpaceLift] using isHomogeneous_X (R := ℂ) (2 : Fin 4)
  · have lin := (((isHomogeneous_C_mul_X (c (e 0)) (0 : Fin 4)).add
      (isHomogeneous_C_mul_X (c (e 1)) (1 : Fin 4))).add
      (isHomogeneous_C_mul_X (c (e 2)) (2 : Fin 4))).add
      (isHomogeneous_C_mul_X (c (e 4)) (3 : Fin 4))
    simpa [cubicCommonSpaceLift,MvPolynomial.algebraMap_eq] using (lin.C_mul (c (e 3))⁻¹).neg
  · simpa [cubicCommonSpaceLift] using isHomogeneous_X (R := ℂ) (3 : Fin 4)

private theorem evalLift {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0) (w : Fin 5 → R)
    (relation : ∑ k, algebraMap ℂ R (c k)*w k = 0) (G : P₅) :
    aeval (w ∘ cubicCommonPlaneCoordinates e)
      (aeval (cubicCommonSpaceLift e c (X : Fin 4 → P₄)) G) =
      aeval w G := by
  let f : P₄ →ₐ[ℂ] R := aeval (w ∘ cubicCommonPlaneCoordinates e)
  have coord : f ∘ X = w ∘ cubicCommonPlaneCoordinates e := by
    funext j
    exact aeval_X _ _
  rw [comp_aeval_apply]
  change aeval (f ∘ cubicCommonSpaceLift e c X) G = _
  rw [cubicCommonSpaceLiftMap,coord,cubicCommonSpaceLiftReconstruct e c live w relation]

set_option maxHeartbeats 900000 in
/-- Over any complex algebra, the one equation in four coordinates and the
linear relation impose all the homogeneous equations of the actual left image. -/
theorem surfaceThreeSpaceChartEquation {K : Type} [Field K] [Algebra ℂ K]
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Branch K) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P₄) {degree : ℕ} (hom : F.IsHomogeneous degree)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (w : Fin 5 → R) (onH : ∑ k,algebraMap ℂ R (c k)*w k = 0) :
    (∀ (P : P₅) (n : ℕ),P.IsHomogeneous n → aeval D.a P = 0 → aeval w P = 0) ↔
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 := by
  let U := cubicCommonPlaneCoordinates e
  constructor
  · intro point
    have van := (kernel F).mpr dvd_rfl
    rw [fibreCentreRayHomogeneous _ _ _ hom,mul_eq_zero] at van
    have zero := Polynomial.C_eq_zero.mp (van.resolve_right (pow_ne_zero _ Polynomial.X_ne_zero))
    exact (aeval_rename U w F).symm.trans
      (point (rename U F) degree hom.rename_isHomogeneous ((aeval_rename U D.a F).trans zero))
  · intro zero G n hG vanish
    let L (j : Fin 5) := cubicCommonSpaceLift e c (X : Fin 4 → P₄) j
    have hL (j : Fin 5) : (L j).IsHomogeneous 1 := by
      obtain ⟨i,rfl⟩ := e.surjective j
      exact liftHomogeneous e c i
    let Q := aeval L G
    have hQ : Q.IsHomogeneous n := by simpa only [one_mul] using hG.aeval L hL
    have value : aeval (D.a ∘ U) Q = 0 := by
      rw [evalLift e c live _ (by simpa only [Algebra.smul_def] using relation),vanish]
    obtain ⟨B,hB⟩ := (kernel Q).mp (by
      rw [fibreCentreRayHomogeneous _ _ _ hQ,value,Polynomial.C_0,zero_mul])
    rw [← evalLift e c live w onH G]
    change aeval (w ∘ U) Q = 0
    rw [hB,map_mul,zero,zero_mul]

/-- The common three-space chart for the cubic image. -/
theorem cubicCommonSpaceEquation {K : Type} [Field K] [Algebra ℂ K]
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Branch K) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (w : Fin 5 → R) (onH : ∑ k,algebraMap ℂ R (c k)*w k = 0) :
    (∀ (P : P₅) (n : ℕ),P.IsHomogeneous n → aeval D.a P = 0 → aeval w P = 0) ↔
      aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 :=
  surfaceThreeSpaceChartEquation D e c live relation F hom kernel w onH

/-- The four-coordinate equation characterizes membership in the actual left
image at complex points of the spanning hyperplane. -/
theorem cubicCommonSpaceEquationAtPoint {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (w : Fin 5 → ℂ) (onH : ∑ k,c k*w k = 0) :
    fibreCentreOnProjectedSurface D.a w ↔ aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 :=
  cubicCommonSpaceEquation D e c live relation F hom kernel w (by simpa using onH)

end
end SquareFreeQuintic
