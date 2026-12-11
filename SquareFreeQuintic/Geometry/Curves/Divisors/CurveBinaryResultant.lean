/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm
import TauCeti.RingTheory.Coprime.Lemmas
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.IntegralKernels

/-! The homogeneous resultants controlling the coordinate contents. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- At a primitive parameter any common divisor of the values of the two
forms divides their binary resultant, including on the two projective axes. -/
theorem curveBinaryContentDivides {F G : MvPolynomial (Fin 2) ℤ}
    {m n : ℕ} (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous n) (pos : m≠0 ∨ n≠0)
    (z : Fin 2 → ℤ) (primitive : IsCoprime (z 0) (z 1))
    (g : ℤ) (left : g ∣ eval z F) (right : g ∣ eval z G) : g ∣ F.binaryResultant G m n := by
  have each (i : Fin 2) : g ∣ F.binaryResultant G m n*z i^(m+n-1) := by
    obtain ⟨A,B,_,_,eqn⟩ := hF.exists_mul_add_mul_eq_C_binaryResultant_mul_X_pow hG pos i
    have ev := congrArg (eval z) eqn
    simp only [map_add,map_mul,map_pow,eval_C,eval_X] at ev
    rw [←ev]
    exact dvd_add (left.mul_left _) (right.mul_left _)
  exact (primitive.pow).dvd_of_dvd_mul_right_of_dvd_mul_right (each 0) (each 1)

/-- Coefficient bound for the Sylvester determinant using the formal
degrees m,n. The actual dehomogenized degrees may be smaller on an axis. -/
theorem curveBinaryResultantHeight (F G : MvPolynomial (Fin 2) ℤ) (m n : ℕ) (H : ℝ) (pos : 0≤H)
    (left : ∀ j, |((aeval ![Polynomial.X,1] F : Polynomial ℤ).coeff j:ℝ)|≤H)
    (right : ∀ j, |((aeval ![Polynomial.X,1] G : Polynomial ℤ).coeff j:ℝ)|≤H) :
    |(F.binaryResultant G m n:ℝ)|≤((m+n).factorial:ℝ)*H^(m+n) := by
  rw [binaryResultant_def,Polynomial.resultant]
  apply (OAI.QuarticPowerFree.det_abs_le_uniform _ H ?_).trans_eq
  · simp only [Fintype.card_fin]
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
      split_ifs
      · exact right _
      · simpa using pos
    · intro k
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
      split_ifs
      · exact left _
      · simpa using pos

end
end SquareFreeQuintic
