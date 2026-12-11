/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurveCofactorMultiples
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveBinaryResultant

/-! The integer form L and the divisibility certificate. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- In integral basis coordinates this is the cubic functional ℓ(x²y)
evaluated on the two binary-form parametrizations. -/
def curveParameterDenominator (T : IntegralEmbeddingChart K 5) (ℓ : 𝓞 K →ₗ[ℤ] ℤ)
    (A B : Fin 5 → MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i,∑ j,∑ k,C (ℓ (T.B i*T.B j*T.B k))*(A i*A j*B k)

theorem curveParameterDenominatorDegree (T : IntegralEmbeddingChart K 5) (ℓ : 𝓞 K →ₗ[ℤ] ℤ)
    (A B : Fin 5 → MvPolynomial (Fin 2) ℤ) (a b : ℕ)
    (left : ∀ i,(A i).IsHomogeneous a) (right : ∀ i,(B i).IsHomogeneous b) :
    (curveParameterDenominator T ℓ A B).IsHomogeneous (2*a+b) := by
  rw [two_mul]
  exact IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    IsHomogeneous.sum _ _ _ fun k _ => (((left i).mul (left j)).mul (right k)).C_mul _

private theorem functionalExpansion (T : IntegralEmbeddingChart K 5) (ℓ : 𝓞 K →ₗ[ℤ] ℤ)
    (α β : 𝓞 K) :
    ℓ (α^2*β)=∑ i,∑ j,∑ k,ℓ (T.B i*T.B j*T.B k)*(T.coord α i*T.coord α j*T.coord β k) := by
  have expand (x : 𝓞 K) : (∑ i,T.coord x i • T.B i)=x := T.B.sum_repr x
  conv_lhs => rw [pow_two,←expand α,←expand β]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp only [mul_comm (T.B j) (T.B i)]
  ring

/-- The cross-multiplied identity for the denominator value on an integral row.
The factor independent of the row is `-μ * ℓ θ` because `ℓ 1 = 0`. -/
theorem curveParameterDenominatorValue (T : IntegralEmbeddingChart K 5) (ℓ : 𝓞 K →ₗ[ℤ] ℤ)
    (one : ℓ 1=0) (θ α β : 𝓞 K) (μ n : ℕ)
    (inc : α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ)) (A B : Fin 5 → MvPolynomial (Fin 2) ℤ)
    (z : Fin 2 → ℤ) (gA gB cA cB : ℤ)
    (left : ∀ i,gA*T.coord α i=cA*eval z (A i)) (right : ∀ i,gB*T.coord β i=cB*eval z (B i)) :
    cA^2*cB*eval z (curveParameterDenominator T ℓ A B)= -((μ:ℤ)*ℓ θ)*gA^2*gB := by
  have fixed : ℓ (α^2*β)= -((μ:ℤ)*ℓ θ) := by
    have eqn : α^2*β=(μ:ℤ) • ((n:ℤ) • (1:𝓞 K)-θ) := by simpa [zsmul_eq_mul] using inc
    rw [eqn,map_smul,map_sub,map_smul,one]; simp
  rw [←fixed,functionalExpansion T ℓ,curveParameterDenominator]
  simp only [map_sum,map_mul,eval_C,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  linear_combination
    (ℓ (T.B i*T.B j*T.B k)) * (-(gA*T.coord α j)*(gB*T.coord β k)*(left i)
     - (cA*eval z (A i))*(gB*T.coord β k)*(left j)
     - (cA*eval z (A i))*(cA*eval z (A j))*(right k))

/-- For a row with `ℓ θ ≠ 0`, `μ > 0` and `gA ∣ RA`, `gB ∣ RB` for nonzero `RA`, `RB`,
the denominator value is nonzero and divides `-μ * ℓ θ * RA^2 * RB`. -/
theorem curveParameterDivisor (T : IntegralEmbeddingChart K 5) (ℓ : 𝓞 K →ₗ[ℤ] ℤ)
    (one : ℓ 1=0) (θ α β : 𝓞 K) (live : ℓ θ≠0) (μ n : ℕ) (pos : 0<μ)
    (inc : α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ)) (A B : Fin 5 → MvPolynomial (Fin 2) ℤ)
    (z : Fin 2 → ℤ) (gA gB cA cB RA RB : ℤ)
    (nrA : RA≠0) (nrB : RB≠0) (divA : gA∣RA) (divB : gB∣RB)
    (left : ∀ i,gA*T.coord α i=cA*eval z (A i)) (right : ∀ i,gB*T.coord β i=cB*eval z (B i)) :
    let L := curveParameterDenominator T ℓ A B
    let M := -((μ:ℤ)*ℓ θ)*RA^2*RB
    M≠0 ∧ eval z L≠0 ∧ eval z L∣M := by
  intro L M
  have fixed := curveParameterDenominatorValue T ℓ one θ α β μ n inc A B z gA gB cA cB left right
  have nz : -((μ:ℤ)*ℓ θ)≠0 := neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast pos.ne') live)
  have norm : M≠0 := mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ nrA)) nrB
  have divides : eval z L ∣ M := by
    have h : eval z L ∣ -((μ:ℤ)*ℓ θ)*gA^2*gB := fixed ▸ dvd_mul_left _ _
    exact h.trans (mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd divA 2)) divB)
  exact ⟨norm,fun zero => norm (zero_dvd_iff.mp (zero ▸ divides)),divides⟩

end
end SquareFreeQuintic
