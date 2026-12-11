/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPlaneScheme
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

/-! The actual affine cubic and the prime of its common coordinate line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "P₃" => MvPolynomial (Fin 3) ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "δ" => TauCeti.dehomogenize (R := ℂ) (3 : Fin 4)

/-- Dehomogenizing a principal homogeneous equation at a nonzero pivot
gives the full evaluation kernel of the three affine ratios. -/
theorem cubicCommonAffineKernel {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 4 → K) (live : x 3 ≠ 0) (F : P₄) (hom : F.IsHomogeneous 3)
    (kernel : ∀ P : P₄, fibreCentreRayMap x P = 0 ↔ F ∣ P) :
    RingHom.ker (aeval (R := ℂ) (fun j : Fin 3 => x ((3 : Fin 4).succAbove j)/x 3)).toRingHom =
      Ideal.span {δ F} := by
  let b (j : Fin 3) := x ((3 : Fin 4).succAbove j)/x 3
  have test (P : P₄) {n : ℕ} (h : P.IsHomogeneous n) :
      aeval b (δ P) = 0 ↔ fibreCentreRayMap x P = 0 := by
    rw [TauCeti.aeval_dehomogenize,Fin.insertNth_one_div_eq_inv_smul _ x live,h.aeval_smul_of_algebra,
      smul_eq_mul,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero live)),
      fibreCentreRayHomogeneous _ _ _ h,mul_eq_zero,or_iff_left (pow_ne_zero _ Polynomial.X_ne_zero),Polynomial.C_eq_zero]
  apply le_antisymm
  · intro P hp
    obtain ⟨Q,hQ,rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (3 : Fin 4) (p := P) le_rfl
    exact Ideal.mem_span_singleton.mpr (map_dvd δ ((kernel Q).mp ((test Q hQ).mp hp)))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show aeval b (δ F) = 0 from
      (test F hom).mpr ((kernel F).mpr dvd_rfl)))

/-- The normalized five affine coordinates with pivot `r 4`, expressed in
the three independent affine variables corresponding to `r 0,r 1,r 2`. -/
def cubicCommonAffineCoordinates (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) : Fin 5 → P₃ :=
  cubicCommonSpaceLift r c ![X 0,X 1,X 2,1]

private theorem affineCoordinatesFromCone (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    δ ∘ cubicCommonSpaceLift r c (X : Fin 4 → P₄) = cubicCommonAffineCoordinates r c := by
  rw [cubicCommonSpaceLiftMap,cubicCommonAffineCoordinates]
  congr 1
  funext j
  change δ (X j) = _
  rw [TauCeti.dehomogenize_X]
  fin_cases j <;> rfl

private theorem affineCoordinateZero (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    cubicCommonAffineCoordinates r c (r 0) = X 0 :=
  congrFun (cubicCommonSpaceLiftProjection r c ![X 0,X 1,X 2,1]) 0

private theorem affineCoordinateOne (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    cubicCommonAffineCoordinates r c (r 1) = X 1 :=
  congrFun (cubicCommonSpaceLiftProjection r c ![X 0,X 1,X 2,1]) 1

private theorem affineCoordinateTwo (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    cubicCommonAffineCoordinates r c (r 2) = X 2 :=
  congrFun (cubicCommonSpaceLiftProjection r c ![X 0,X 1,X 2,1]) 2

private theorem affineCoordinatePivot (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    cubicCommonAffineCoordinates r c (r 4) = 1 :=
  congrFun (cubicCommonSpaceLiftProjection r c ![X 0,X 1,X 2,1]) 3

private def affineLineEvaluation : P₃ →ₐ[ℂ] Polynomial ℂ :=
  aeval ![0,0,Polynomial.X]

private theorem affineLineKernel : RingHom.ker affineLineEvaluation.toRingHom =
    Ideal.span {X (0 : Fin 3),X 1} := by
  classical
  let E := affineLineEvaluation
  let S : Set (Fin 3) := {0,1}
  let v (j : Fin 3) : P₃ := if j ∈ Sᶜ then X j else 0
  have image : (X : Fin 3 → P₃) '' S = {X 0,X 1} := by rw [Set.image_insert_eq,Set.image_singleton]
  have spanEq : Ideal.span {X (0 : Fin 3),X 1} = RingHom.ker (aeval (R := ℂ) v).toRingHom := by
    rw [←image,span_X_image_eq_ker_aeval_ite_mem]
    congr 1
  have comp : (Polynomial.aeval (X (2 : Fin 3) : P₃)).comp E = aeval v := by
    apply algHom_ext
    intro j
    fin_cases j <;> simp [v,S,E,affineLineEvaluation]
  apply le_antisymm
  · intro f hz
    rw [spanEq,←comp]
    change Polynomial.aeval (X (2 : Fin 3) : P₃) (E f) = 0
    change E f = 0 at hz
    rw [hz,map_zero]
  · apply Ideal.span_le.mpr
    rw [Set.insert_subset_iff,Set.singleton_subset_iff]
    constructor <;> simp [affineLineEvaluation,RingHom.mem_ker]

private theorem missingCoordinate (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) :
    affineLineEvaluation (cubicCommonAffineCoordinates r c (r 3)) =
      -(Polynomial.C (c (r 3))⁻¹*(Polynomial.C (c (r 2))*Polynomial.X+Polynomial.C (c (r 4)))) := by
  simp [cubicCommonAffineCoordinates,cubicCommonSpaceLift,affineLineEvaluation,MvPolynomial.algebraMap_eq]

set_option maxHeartbeats 950000 in
/-- At the generic point of the common line, the factor multiplying the
second vanishing coordinate in the first plane section is a unit. -/
theorem cubicCommonLineAffineFactor (r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ j,c j ≠ 0) (F : P₄) (A B : ℂ) (bnz : B ≠ 0)
    (formula : ∀ w : Fin 5 → ℂ, w (r 0) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates r) F = w (r 1)*w (r 4)*(A*w (r 2)+B*w (r 3))) :
    let y := cubicCommonAffineCoordinates r c
    let L := C A*X (2 : Fin 3)+C B*y (r 3)
    ∃ T : P₃, δ F = X 0*T+X 1*L ∧ L ∉ Ideal.span {X (0 : Fin 3),X 1} := by
  intro y L
  let Z := cubicCommonSpaceLift r c (X : Fin 4 → P₄)
  have factor := map_dvd δ (cubicCommonPlanePolynomialCongruence r r c (live _) (live _) F A B formula)
  have down (j : Fin 5) : δ (Z j) = y j := congrFun (affineCoordinatesFromCone r c) j
  have con : X (0 : Fin 3) ∣ δ F-X 1*L := by
    change δ (Z (r 0)) ∣ δ (F - Z (r 1)*Z (r 4)*(C A*Z (r 2)+C B*Z (r 3))) at factor
    have δC (s : ℂ) : δ (C s : P₄) = C s := (δ : P₄ →ₐ[ℂ] P₃).commutes s
    simpa only [map_sub,map_mul,map_add,δC,down,affineCoordinateZero,affineCoordinateOne,
      affineCoordinateTwo,affineCoordinatePivot,mul_one,L,y] using factor
  obtain ⟨T,hT⟩ := con
  refine ⟨T,by linear_combination hT,?_⟩
  intro inPrime
  rw [←affineLineKernel] at inPrime
  change affineLineEvaluation L = 0 at inPrime
  have coeff := congrArg (fun P : Polynomial ℂ => P.coeff 0) inPrime
  have E_C (s : ℂ) : affineLineEvaluation (C s) = Polynomial.C s := affineLineEvaluation.commutes s
  have E_X : affineLineEvaluation (X (2 : Fin 3)) = Polynomial.X := aeval_X ..
  simp only [L,map_add,map_mul,E_C,E_X,y,missingCoordinate,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_zero,Polynomial.coeff_C_zero,Polynomial.coeff_neg,Polynomial.coeff_zero,
    mul_zero,zero_add] at coeff
  exact mul_ne_zero bnz (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (live _)) (live _))) coeff

end
end SquareFreeQuintic
