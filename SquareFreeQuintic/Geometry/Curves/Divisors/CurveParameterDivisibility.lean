/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveBlockContent
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveParameterDenominator

/-! Common multiples and height bounds for curve denominator values. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Cross-product equalities give an integer multiple of `v` after scaling `x`
by the gcd of the coordinates of `v`. -/
theorem curveIntegralProjectiveScale (x v : Fin 5 → ℤ)
    (cross : ∀ i j,x i*v j=x j*v i) :
    ∃ c : ℤ,∀ i,Finset.univ.gcd v*x i=c*v i := by
  classical
  obtain ⟨b,sum⟩ := Finset.univ.gcd_eq_sum_mul v
  refine ⟨∑ j,x j*b j,?_⟩
  intro i
  rw [sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination b j * cross i j

/-- The linear functional and constant factor are fixed before the binary forms.
For each pair of base-point-free systems, a nonzero integer of bounded height is divisible
by the nonzero denominator values on primitive integral rows satisfying incidence. -/
theorem curveParameterDenominatorCommonMultiple {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (pos : 0<μ) :
    ∃ (ℓ : 𝓞 K →ₗ[ℤ] ℤ) (C : ℤ),ℓ 1=0 ∧ ℓ θ≠0 ∧ C= -((μ:ℤ)*ℓ θ) ∧ C≠0 ∧
    ∀ (A B : Fin 5 → MvPolynomial (Fin 2) ℤ) (a b : ℕ),0<a → 0<b →
    (∀ i,(A i).IsHomogeneous a) → (∀ i,(B i).IsHomogeneous b) →
    (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,aeval z (A i)≠0) → (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,aeval z (B i)≠0) →
    ∀ H : ℝ,0≤H → (∀ i j, |((aeval ![Polynomial.X,1] (A i) : Polynomial ℤ).coeff j:ℝ)|≤H) →
    (∀ i j, |((aeval ![Polynomial.X,1] (B i) : Polynomial ℤ).coeff j:ℝ)|≤H) →
    ∃ RA RB : ℤ, let M := C*RA^2*RB
      let bound (d : ℕ) := ((d+d).factorial:ℝ)*(5*(1+4*(d:ℝ))^4*H)^(d+d)
      let L := curveParameterDenominator T ℓ A B
      L.IsHomogeneous (2*a+b) ∧ M≠0 ∧ |(M:ℝ)|≤|(C:ℝ)| *(bound a)^2*bound b ∧
      ∀ (z : Fin 2 → ℤ),IsCoprime (z 0) (z 1) → ∀ (α β : 𝓞 K) (n : ℕ),
        α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ) →
        (∀ i j,T.coord α i*eval z (A j)=T.coord α j*eval z (A i)) →
        (∀ i j,T.coord β i*eval z (B j)=T.coord β j*eval z (B i)) →
        Finset.univ.gcd (fun i => eval z (A i)) ∣ RA ∧
        Finset.univ.gcd (fun i => eval z (B i)) ∣ RB ∧ eval z L≠0 ∧ eval z L∣M := by
  obtain ⟨ℓ,one,nz⟩ := cofactorIntegralFunctional f degree θ model
  have live : -((μ:ℤ)*ℓ θ)≠0 := neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast pos.ne') nz)
  refine ⟨ℓ,_,one,nz,rfl,live,?_⟩
  intro A B a b ha hb homA homB freeA freeB H hH sizeA sizeB
  obtain ⟨RA,na,sa,contentA⟩ := curveBlockContent A a ha homA freeA H hH sizeA
  obtain ⟨RB,nb,sb,contentB⟩ := curveBlockContent B b hb homB freeB H hH sizeB
  refine ⟨RA,RB,curveParameterDenominatorDegree T ℓ A B a b homA homB,
    mul_ne_zero (mul_ne_zero live (pow_ne_zero _ na)) nb,?_,?_⟩
  · push_cast
    rw [abs_mul,abs_mul,abs_pow]
    gcongr
  · intro z primitive α β n inc crossA crossB
    let gA := Finset.univ.gcd (fun i => eval z (A i))
    let gB := Finset.univ.gcd (fun i => eval z (B i))
    obtain ⟨cA,left⟩ := curveIntegralProjectiveScale (T.coord α) _ crossA
    obtain ⟨cB,right⟩ := curveIntegralProjectiveScale (T.coord β) _ crossB
    have gRA := contentA z primitive gA (fun i => Finset.gcd_dvd (Finset.mem_univ i))
    have gRB := contentB z primitive gB (fun i => Finset.gcd_dvd (Finset.mem_univ i))
    exact ⟨gRA,gRB,(curveParameterDivisor T ℓ one θ α β nz μ n pos inc A B z
      gA gB cA cB RA RB na nb gRA gRB left right).2⟩

end
end SquareFreeQuintic
