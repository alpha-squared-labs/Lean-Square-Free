/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreLinePencil
import Mathlib.Tactic

/-! The univariate characteristic polynomial of the actual finite affine section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ

/-- The characteristic polynomial of multiplication by the parallel-line
coordinate on the scheme-theoretic section, with its nilpotents retained. -/
def fibreCentrePencilCharacteristic (J : Ideal A₂) [Module.Finite ℂ (A₂ ⧸ J)] (l : ℂ) : Polynomial ℂ :=
  (Algebra.lmul ℂ (A₂ ⧸ J) (Ideal.Quotient.mk J (X 0+C l*X 1))).charpoly

/-- Evaluation at t is the determinant of multiplication by the third cutting equation. -/
theorem fibreCentrePencilCharacteristicEval (J : Ideal A₂) [Module.Finite ℂ (A₂ ⧸ J)] (l t : ℂ) :
    (fibreCentrePencilCharacteristic J l).eval t =
      Algebra.norm ℂ (Ideal.Quotient.mk J (fibreCentreDualEquation ![t,1,l])) := by
  have eqn : fibreCentreDualEquation ![t,1,l] = C t-(X 0+C l*X 1) := by
    simp [fibreCentreDualEquation,Fin.sum_univ_two]
  rw [eqn,fibreCentrePencilCharacteristic,LinearMap.eval_charpoly,Algebra.norm_apply,map_sub (Ideal.Quotient.mk J),map_sub (Algebra.lmul ℂ (A₂ ⧸ J))]
  congr 2
  exact ((Algebra.lmul ℂ (A₂ ⧸ J)).commutes t).symm

/-- All roots of the characteristic polynomial, with their local algebra
lengths. The product also works when different points have the same label. -/
theorem fibreCentrePencilCharacteristicFactors (J : Ideal A₂) [Module.Finite ℂ (A₂ ⧸ J)] (l : ℂ)
    (w : (Fin 2 → ℂ) →₀ ℕ) (lengths : ∀ z,(w z : ℕ∞)=planePointIdealLength z J) :
    fibreCentrePencilCharacteristic J l = ∏ z∈w.support,(Polynomial.X-Polynomial.C (z 0+l*z 1))^(w z) := by
  apply Polynomial.funext
  intro t
  rw [fibreCentrePencilCharacteristicEval,fibreCentreAffineNorm J w lengths]
  simp [Polynomial.eval_prod,fibreCentreDualEquation,Fin.sum_univ_two]

/-- The original pivot weight gives a power of the parameter dividing the
actual characteristic polynomial, even for a nonreduced source section. -/
theorem fibreCentrePencilPivotFactor {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (h : Fin 3) (B : A₃) (D : A₂) (through : D∈fibreCentreOrigin 2 ℂ) (l : ℂ) :
    let J := (RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom).map (fibreCentrePlaneChart k h B D).toRingHom
    ∀ fin : Module.Finite ℂ (A₂ ⧸ J), Polynomial.X^m ∣ @fibreCentrePencilCharacteristic J fin l := by
  classical
  intro J fin
  obtain ⟨w,len,_⟩ := @fibreCentreAffineCycle 2 J fin
  have lower := fibreCentrePlaneChartLength x i k m weight h B D through
  change (m:ℕ∞) ≤ planePointIdealLength 0 J at lower
  rw [←len] at lower
  have le : m≤w 0 := by exact_mod_cast lower
  rw [fibreCentrePencilCharacteristicFactors J l w len]
  by_cases live : w 0=0
  · simp [show m=0 by omega]
  · have div := Finset.dvd_prod_of_mem (fun z : Fin 2 → ℂ => (Polynomial.X-Polynomial.C (z 0+l*z 1))^(w z))
        (Finsupp.mem_support_iff.mpr live)
    exact (pow_dvd_pow Polynomial.X le).trans (by simpa using div)

end
end SquareFreeQuintic
