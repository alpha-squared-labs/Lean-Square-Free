/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineLocal
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonLineEvaluation
public import SquareFreeQuintic.Geometry.Surfaces.Lines.SurfaceLineFraction
import Mathlib.Tactic

/-! Compatibility of the two affine restrictions in the original line's residue field. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

set_option maxHeartbeats 1300000 in
/-- The polynomial chart of the first common line evaluates in the residue
field of its original DVR, with parameter the corresponding original
coordinate ratio. -/
theorem cubicCommonLineFraction {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e r : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0)
    (F : MvPolynomial (Fin 4) ℂ) (p : Fin 4) (chart : CubicCommonAffineChart D e c F p)
    (r₀ : r 0 = e 0) (r₁ : r 1 = e 1) (r₄ : r 4 = cubicCommonPlaneCoordinates e p)
    (line : CubicCommonPivotRing F p →ₐ[ℂ] Polynomial ℂ)
    (lineValues : ∀ i, line (cubicCommonPivotCoordinates e c F p i) = cubicCommonLineCoordinates r c i)
    (C : CubicCommonLineChart D e) (z : C.R) (u : ℂ)
    (trans : Transcendental ℂ (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4)))) :
    let A := CubicCommonPivotRing F p
    let _ : Algebra A K := chart.fieldAlgebra
    ∀ a b : A, (line b).eval u ≠ 0 →
      algebraMap C.R K z = algebraMap A K a / algebraMap A K b →
      residue C.R z =
        Polynomial.aeval (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))) (line a) /
          Polynomial.aeval (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))) (line b) := by
  classical
  intro A aK a b nonvanishing value
  let _ : IsScalarTower ℂ A K := chart.tower
  let g := IsScalarTower.toAlgHom ℂ A K
  let h := IsScalarTower.toAlgHom ℂ C.R K
  let red := IsScalarTower.toAlgHom ℂ C.R (ResidueField C.R)
  let x := cubicCommonPivotCoordinates e c F p
  have hinj : Function.Injective h := IsFractionRing.injective _ _
  have nonzero : C.left (r 4) ∉ maximalIdeal C.R := (C.support _).not.mpr
    (not_or.mpr ⟨r₀ ▸ r.injective.ne (by decide), r₁ ▸ r.injective.ne (by decide)⟩)
  let v := (notMem_maximalIdeal.mp nonzero).unit
  have vv : (v : C.R) = C.left (r 4) := IsUnit.unit_spec _
  let w (i : Fin 5) := C.left i * (↑v⁻¹ : C.R)
  have wvalues (i : Fin 5) : h (w i) = g (x i) := by
    change algebraMap C.R K (C.left i * ↑v⁻¹) = algebraMap A K (x i)
    rw [map_mul, map_units_inv, vv, C.ratios, C.ratios, ← div_eq_mul_inv,
      div_div_div_cancel_right₀ (D.unitCoords _).1, chart.values, r₄]
  obtain ⟨_, relation, _, generates⟩ := cubicCommonPivotCoordinates_spec e c (live _) F p
  have xrel : ∑ i, algebraMap ℂ A (c i) * x i = 0 := relation
  have wrel : ∑ i, algebraMap ℂ (ResidueField C.R) (c i) * red (w i) = 0 := by
    have eq : ∑ i, algebraMap ℂ C.R (c i) * w i = 0 := by
      apply hinj
      simp only [map_sum, map_mul, AlgHom.commutes, map_zero, wvalues]
      simpa only [map_sum, map_mul, AlgHom.commutes, map_zero] using congrArg g xrel
    simpa only [map_sum, map_mul, AlgHom.commutes, map_zero] using congrArg red eq
  have wzero₀ : red (w (r 0)) = 0 := (residue_eq_zero_iff _).mpr
    ((maximalIdeal C.R).mul_mem_right _ ((C.support _).mpr (Or.inl r₀)))
  have wzero₁ : red (w (r 1)) = 0 := (residue_eq_zero_iff _).mpr
    ((maximalIdeal C.R).mul_mem_right _ ((C.support _).mpr (Or.inr r₁)))
  have wp : red (w (r 4)) = 1 := by rw [show w (r 4) = 1 from Units.mul_inv_of_eq vv, map_one]
  have tvalue : red (w (r 2)) = residue C.R (C.left (r 2)) / residue C.R (C.left (r 4)) := by
    dsimp only [w]
    rw [map_mul, map_units_inv, vv, div_eq_mul_inv]
    rfl
  have lineEval (i : Fin 5) :
      Polynomial.aeval (residue C.R (C.left (r 2)) / residue C.R (C.left (r 4))) (line (x i)) =
        residue C.R (w i) := by
    rw [← tvalue, lineValues]
    exact congrFun (cubicCommonLineCoordinatesEval r c (live _) (red ∘ w) wzero₀ wzero₁ wp wrel) i
  exact affineLineResidueOfFraction x generates g h hinj w
    (fun i => (wvalues i).symm) line _ trans lineEval z a b u nonvanishing value

end
end SquareFreeQuintic
