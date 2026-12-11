/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.QuadraticWindowLayers
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowLayers
public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowDiagonalContact

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
open scoped Classical

/-- Centering and clearing a right-linear pencil multiplies both Laurent
coefficient layers by the same explicit product of squared coordinates. -/
theorem rightLinearWindowCentered {r l : ℕ} (P : BiPoly (r+1)) (degree : bidegree P l 1)
    (roots : Fin (r+1) → ℂ) (center : Fin r → ℂ) (units : ∀ j, center j ≠ 0) (s c : ℂ) :
    let z := Fin.cons 1 center
    let g := c*∏ i, (z i)^2
    let v := exponent (h := r+1) (l := l) (s := 1)
    let U : Fin (r+1) → MvPolynomial (Option (Fin r)) ℂ := Fin.cons 1 (fun i => C (center i)+X (some i))
    let t : MvPolynomial (Option (Fin r)) ℂ := C s*X none
    let Y := fun i => (1-C (roots i)*t)*∏ j ∈ univ.erase i, (U j)^2
    C c*eval₂Hom C (Sum.elim U Y) P = rightLinearWindowLayers (fun i => (center i)⁻¹)
      (fun e => g*boundaryCoefficient P z (v e)) (fun e => -s*(g*externalCoefficient P z roots (v e))) := by
  intro z g v U t Y
  have zn (i) : z i ≠ 0 := by cases i using Fin.cases <;> simp [z,units]
  have powers (e : ExponentBox (r+1) l 1) : (∏ i, (z i)^((e i).val)) =
      (∏ i, (z i)^2)*∏ i, z i^(v e i) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl; intro i _
    change _ = (z i)^2*(z i)^((e i).val-2*(1:ℤ))
    rw [show ((z i)^2) = (z i)^(2:ℤ) by simp,← zpow_add₀ (zn i)]
    rw [show (2:ℤ)+((e i).val-2*(1:ℤ)) = (e i).val by omega,zpow_natCast]
  have left (e : ExponentBox (r+1) l 1) : c*(∏ i, z i^(e i).val)*boundaryCoefficient P 1 (v e) =
      g*boundaryCoefficient P z (v e) := by simp [powers,g,boundaryCoefficient,mul_assoc]
  have right (e : ExponentBox (r+1) l 1) : c*(∏ i, z i^(e i).val)*externalCoefficient P 1 roots (v e) =
      g*externalCoefficient P z roots (v e) := by simp [powers,g,externalCoefficient,mul_assoc]
  have columns (e : ExponentBox (r+1) l 1) : ∏ i, U i^(e i).val =
      C (∏ i, z i^(e i).val)*windowBinomialColumn (fun i => (center i)⁻¹) e := by
    rw [Fin.prod_univ_succ (fun i => U i^(e i).val),Fin.prod_univ_succ (fun i => z i^(e i).val)]
    simp only [U,z,Fin.cons_zero,Fin.cons_succ,one_pow,one_mul,windowBinomialColumn,Fintype.prod_option,
      Option.elim'_none,Option.elim'_some,pow_zero,map_prod,map_pow,← prod_mul_distrib,← mul_pow]
    apply prod_congr rfl; intro i _
    apply congrArg (fun x : MvPolynomial (Option (Fin r)) ℂ => x^(e i.succ).val)
    rw [mul_add,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ (units i),map_one,one_mul]
  change C c*eval₂Hom C (Sum.elim U (fun i => (1-C (roots i)*t)*∏ j ∈ univ.erase i, U j^2)) P = _
  rw [rightLinearWindowPencil C P degree roots U t]
  simp only [mul_sum,rightLinearWindowLayers,columns]
  apply sum_congr rfl; intro e _
  rw [← left,← right]
  simp only [map_mul,map_neg]
  dsimp only [t,v]
  ring

/-- Centering and clearing the (2,1) pencil multiplies both Laurent
coefficient layers by the same explicit product of squared coordinates. -/
theorem quadraticWindowCentered (P : BiPoly 4) (degree : bidegree P 2 1)
    (roots : Fin 4 → ℂ) (center : Fin 3 → ℂ) (units : ∀ j, center j ≠ 0) (s c : ℂ) :
    let z := Fin.cons 1 center
    let g := c*∏ i, (z i)^2
    let v := exponent (h := 4) (l := 2) (s := 1)
    let U : Fin 4 → MvPolynomial (Option (Fin 3)) ℂ := Fin.cons 1 (fun i => C (center i)+X (some i))
    let t : MvPolynomial (Option (Fin 3)) ℂ := C s*X none
    let Y := fun i => (1-C (roots i)*t)*∏ j ∈ univ.erase i, (U j)^2
    C c*eval₂Hom C (Sum.elim U Y) P = quadraticWindowLayers (fun i => (center i)⁻¹)
      (fun e => g*boundaryCoefficient P z (v e)) (fun e => -s*(g*externalCoefficient P z roots (v e))) :=
  rightLinearWindowCentered P degree roots center units s c

/-- Recover the two layers of the actual polynomial encoded in the
window chart. The coefficient encoding contributes a common nonzero scalar. -/
theorem rightLinearWindowChartLayers {r l : ℕ} (P : BiPoly (r+1)) (degree : bidegree P l 1) (nz : P ≠ 0)
    (roots : Fin (r+1) → ℂ) (s : ℂ) (center : Fin r → ℂ) (units : ∀ j, center j ≠ 0)
    (H : ℝ) (one : 1 ≤ H) (sc : ‖s‖ ≤ H) (ct : ∀ i, ‖center i‖ ≤ H) :
    let z := Fin.cons 1 center
    let v := exponent (h := r+1) (l := l) (s := 1)
    let p := windowEquationParameter (l := l) (s := 1) P s center
    ∃ g : ℂ, g ≠ 0 ∧ map (eval p) (windowClearedEquation l 1 roots) =
      rightLinearWindowLayers (fun i => (center i)⁻¹) (fun e => g*boundaryCoefficient P z (v e))
        (fun e => -s*(g*externalCoefficient P z roots (v e))) := by
  intro z v p
  obtain ⟨c,cn,eqn⟩ := (windowEquationEncoding P degree nz s center H one sc ct).2
  have zn (i) : z i ≠ 0 := by cases i using Fin.cases <;> simp [z,units]
  refine ⟨c*∏ i, (z i)^2,mul_ne_zero cn (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (zn i)),?_⟩
  rw [windowClearedEquation,pairedTaylorSpecialization,eqn,map_mul]
  simpa only [eval₂Hom_C,eval_X,p,windowEquationParameter,Sum.elim_inl,Option.elim'_some,Option.elim'_none,z,v] using rightLinearWindowCentered P degree roots center units s c


/-- Recover the two layers of the actual polynomial encoded in the
window chart. The coefficient encoding contributes a common nonzero scalar. -/
theorem quadraticWindowChartLayers (P : BiPoly 4) (degree : bidegree P 2 1) (nz : P ≠ 0)
    (roots : Fin 4 → ℂ) (s : ℂ) (center : Fin 3 → ℂ) (units : ∀ j, center j ≠ 0)
    (H : ℝ) (one : 1 ≤ H) (sc : ‖s‖ ≤ H) (ct : ∀ i, ‖center i‖ ≤ H) :
    let z := Fin.cons 1 center
    let v := exponent (h := 4) (l := 2) (s := 1)
    let p := windowEquationParameter (l := 2) (s := 1) P s center
    ∃ g : ℂ, g ≠ 0 ∧ map (eval p) (windowClearedEquation 2 1 roots) =
      quadraticWindowLayers (fun i => (center i)⁻¹) (fun e => g*boundaryCoefficient P z (v e))
        (fun e => -s*(g*externalCoefficient P z roots (v e))) :=
  rightLinearWindowChartLayers P degree nz roots s center units H one sc ct

end
end SquareFreeQuintic
