/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveOriginalGraph
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveParameterDivisibility

/-! A curve divisor certificate from integral parameter rows with distinct affine parameters. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A bound on the absolute value of the common multiple. -/
def curveDivisorHeightBound (a b : ℕ) (H : ℝ) (C₀ : ℤ) : ℝ :=
  let height (d : ℕ) := integralKernelHeight (5*(d+1)) (2*H^(d+1))
  let B₀ := max (height a) (height b)
  let bound (d : ℕ) := ((d+d).factorial:ℝ)*(5*(1+4*(d:ℝ))^4*B₀)^(d+d)
  |(C₀:ℝ)| *(bound a)^2*bound b

/-- Integral lifts and a nonzero common multiple of the denominator values
at every primitive integral row of the same parameterization. -/
def CurveDivisorCertificate {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ)
    (factorCondition : MvPolynomial (Fin 2) ℤ → Prop := fun _ => True) : Prop :=
  let height (d : ℕ) := integralKernelHeight (5*(d+1)) (2*H^(d+1))
  ∃ (A B : Fin 5 → MvPolynomial (Fin 2) ℤ) (cA cB : ℂ) (RA RB : ℤ),
    let G := curveParameterDenominator T ℓ A B
    let M := C₀*RA^2*RB
    cA≠0 ∧ cB≠0 ∧ (∀ i,map (Int.castRingHom ℂ) (A i)=C cA*F.left i) ∧
    (∀ i,map (Int.castRingHom ℂ) (B i)=C cB*F.right i) ∧
    (∀ i j, abs (((aeval ![Polynomial.X,1] (A i) : Polynomial ℤ).coeff j):ℝ)≤height a ∧
      abs (((aeval ![Polynomial.X,1] (B i) : Polynomial ℤ).coeff j):ℝ)≤height b) ∧
    G.IsHomogeneous (2*a+b) ∧ M≠0 ∧ |(M:ℝ)| ≤ curveDivisorHeightBound a b H C₀ ∧ factorCondition G ∧
    ∀ (u : ℕ × ℕ) (row : CurveParameterRow T θ μ m F H u), let z := ![row.s,row.t]
      Finset.univ.gcd (fun i => eval z (A i)) ∣ RA ∧ Finset.univ.gcd (fun i => eval z (B i)) ∣ RB ∧
      eval z G≠0 ∧ eval z G∣M

/-- Integral lifts of a single projective point satisfy all cross equations. -/
theorem curveIntegralRowCross (Q : Fin 5 → MvPolynomial (Fin 2) ℤ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ)
    (x : Fin 5 → ℤ) (s t : ℤ) (c k : ℂ) (lift : ∀ i,map (Int.castRingHom ℂ) (Q i)=C c*F i)
    (actual : ∀ i,(x i:ℂ)=k*eval ![(s:ℂ),(t:ℂ)] (F i)) :
    ∀ i j,x i*eval ![s,t] (Q j)=x j*eval ![s,t] (Q i) := by
  let φ := Int.castRingHom ℂ
  have coords : φ ∘ ![s,t]=![(s:ℂ),(t:ℂ)] := funext fun k => by fin_cases k <;> rfl
  have val (i) : (eval ![s,t] (Q i):ℂ)=c*eval ![(s:ℂ),(t:ℂ)] (F i) := by
    change φ (eval _ _)=_
    rw [map_eval,coords,show map φ (Q i)=C c*F i from lift i,map_mul,eval_C]
  intro i j
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul,Int.cast_mul,actual,actual,val,val]
  ring

/-- More than `2 * max a b` rows with distinct finite parameters recover both integral
blocks up to scaling and give a divisor certificate for every row, including infinity. -/
theorem curveDivisorCertificateOfDistinctSamples {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (f : IntPoly) (degree : 3≤f.natDegree) (θ : 𝓞 L) (model : RootModel f θ) (μ : ℕ) (pos : 0<μ) :
    ∃ (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ),ℓ 1=0 ∧ ℓ θ≠0 ∧ C₀= -((μ:ℤ)*ℓ θ) ∧ C₀≠0 ∧
    ∀ (a b m : ℕ) (F : CurveParameterForms a b) (H : ℝ),0<a → 0<b → 1≤H →
      ∀ {ι : Type} [Fintype ι] (u : ι → ℕ × ℕ) (row : ∀ r,CurveParameterRow T θ μ m F H (u r)),
      (∀ r,(row r).t≠0) → Function.Injective (fun r => ((row r).s:ℂ)/((row r).t:ℂ)) →
      2*max a b<Fintype.card ι → CurveDivisorCertificate T θ μ m ℓ C₀ F H := by
  obtain ⟨ℓ,C₀,one,nt,ceq,nc,cert⟩ := curveParameterDenominatorCommonMultiple T f degree θ model μ pos
  refine ⟨ℓ,C₀,one,nt,ceq,nc,?_⟩
  intro a b m F H ha hb hH ι _ u row finite distinct many
  have inverse (c x y : ℂ) (nc : c≠0) (id : x=c*y) : y=c⁻¹*x := by rw [id,inv_mul_cancel_left₀ nc]
  obtain ⟨A,cA,na,liftA,da,fa,sizeA⟩ := curveIntegralParameterForms a F.left F.left_degree F.left_free
    _ _ finite (fun r => T.coord (row r).α) H hH (fun r => (row r).parameter_bound.1) (fun r => (row r).parameter_bound.2)
    (fun r i => ((row r).coord_bound i).1) distinct (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (le_max_left ..)) many)
    (fun r => ⟨_,inv_ne_zero (row r).scaleA,fun i => inverse _ _ _ (row r).scaleA ((row r).left i)⟩)
  obtain ⟨B,cB,nb,liftB,db,fb,sizeB⟩ := curveIntegralParameterForms b F.right F.right_degree F.right_free
    _ _ finite (fun r => T.coord (row r).β) H hH (fun r => (row r).parameter_bound.1) (fun r => (row r).parameter_bound.2)
    (fun r i => ((row r).coord_bound i).2) distinct (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (le_max_right ..)) many)
    (fun r => ⟨_,inv_ne_zero (row r).scaleB,fun i => inverse _ _ _ (row r).scaleB ((row r).right i)⟩)
  have nonneg := (abs_nonneg _).trans (sizeA 0 0)
  obtain ⟨RA,RB,hom,live,bound,all⟩ := cert A B a b ha hb da db fa fb _ (nonneg.trans (le_max_left ..))
    (fun i j => (sizeA i j).trans (le_max_left ..)) (fun i j => (sizeB i j).trans (le_max_right ..))
  refine ⟨A,B,cA,cB,RA,RB,na,nb,liftA,liftB,fun i j => ⟨sizeA i j,sizeB i j⟩,hom,live,bound, trivial,?_⟩
  intro w rw
  exact all ![rw.s,rw.t] rw.primitive rw.α rw.β w.1 rw.incidence
    (curveIntegralRowCross A F.left _ _ _ _ _ liftA rw.left) (curveIntegralRowCross B F.right _ _ _ _ _ liftB rw.right)

end
end SquareFreeQuintic
