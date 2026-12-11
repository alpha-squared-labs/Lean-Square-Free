/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveSinglePoleSlices

/-! The cubic integral functional on the complex embedding coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree Matrix
open scoped NumberField
noncomputable section

/-- Extending the integral functional to the split complex algebra gives
one weight per embedding. Its value on one is the sum of the weights. -/
theorem curveEmbeddingFunctional {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) :
    ∃ w : Fin 5 → ℂ, (∑ i,w i)=(ℓ 1:ℂ) ∧
      ∀ a : 𝓞 L, ∑ i,w i*T.σ i (a:L)=(ℓ a:ℂ) := by
  let w (i : Fin 5) := ∑ h,(ℓ (T.B h):ℂ)*T.A⁻¹ h i
  have fine (a : 𝓞 L) : ∑ i,w i*T.σ i (a:L)=(ℓ a:ℂ) := by
    have id := congrArg ℓ (T.B.sum_repr a)
    simp only [map_sum,map_smul,smul_eq_mul] at id
    have changeBasis (h) := congrFun (T.inverse_coordinates a) h
    calc
      _ = ∑ h,(ℓ (T.B h):ℂ)*(T.A⁻¹.mulVec (fun i => T.σ i (a:L))) h := by
        dsimp only [w,Matrix.mulVec,dotProduct]
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [sum_comm]
      _ = ∑ h,(T.coord a h:ℂ)*(ℓ (T.B h):ℂ) := by
        apply sum_congr rfl
        intro h _; rw [changeBasis,mul_comm]
      _ = _ := by exact_mod_cast id
  exact ⟨w,by simpa using fine 1,fine⟩

/-- The integral cubic becomes the weighted sum of the five split cubic
coordinates. This identity holds at all complex projective parameters. -/
theorem curveComplexDenominator {L : Type} [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (U V : Fin 5 → MvPolynomial (Fin 2) ℤ)
    (w : Fin 5 → ℂ) (functional : ∀ a : 𝓞 L, ∑ i,w i*T.σ i (a:L)=(ℓ a:ℂ)) (z : Fin 2 → ℂ) :
    let ev := eval₂Hom (Int.castRingHom ℂ) z
    let A := T.A.mulVec (fun i => ev (U i))
    let B := T.A.mulVec (fun i => ev (V i))
    ev (curveParameterDenominator T ℓ U V)=∑ i,w i*(A i)^2*B i := by
  intro ev A B
  have value (i j k : Fin 5) : (ℓ (T.B i*T.B j*T.B k):ℂ)=∑ h,w h*(T.A h i*T.A h j*T.A h k) := by
    have e := (functional (T.B i*T.B j*T.B k)).symm
    simpa only [Subalgebra.coe_mul,map_mul,IntegralEmbeddingChart.A,T.compatible] using e
  have const (v : ℤ) : ev (C v)=(v:ℂ) := eval₂Hom_C ..
  simp only [curveParameterDenominator,map_sum,map_mul,const,value,Finset.sum_mul]
  dsimp only [A,B,Matrix.mulVec,dotProduct]
  simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    arg 2; ext j
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

/-- For every point at infinity on the original branch, both projective
coordinates equal the two parameter blocks at the same rational root. -/
theorem curveSinglePoleInfinityPoint {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (D : Branch K) (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (μ m : ℕ)
    (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (ann : ℓ 1=0) (C₀ : ℤ) {a b : ℕ} (F : CurveParameterForms a b)
    (H : ℝ) (cost : ℕ → Prop) (cover : curveFormsCover T D F)
    (slices : CurvePoleSlices T θ μ m ℓ C₀ F H cost) :
    ∃ A B : Fin 5 → ℂ, ∀ x y : Fin 5 → ℂ,onBranch D x y →
      (∀ i,x i^2*y i=x 0^2*y 0) → ∃ l r : ℂˣ, x=(l:ℂ) • A ∧ y=(r:ℂ) • B := by
  obtain ⟨U,V,h,k,p,q,s,t,c,M,Z,nh,nk,fl,fr,det,nc,power,_⟩ := slices
  let root : Fin 2 → ℂ := ![-(q:ℂ),(p:ℂ)]
  let block (f : Fin 5 → MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) := T.A.mulVec (fun i => eval z (f i))
  refine ⟨block F.left root,block F.right root,?_⟩
  intro x y pt inf
  obtain ⟨z,l,r,nz,nl,nr,left,right⟩ := cover x y pt
  have liftBlock (v : Fin 5 → ℂ) (f : Fin 5 → MvPolynomial (Fin 2) ℂ) (g : ℂ)
      (values : ∀ i,T.A⁻¹.mulVec v i=g*eval z (f i)) : v=g • block f z := by
    have eqn : T.A⁻¹.mulVec v=g • (fun i => eval z (f i)) := funext values
    simpa only [mulVec_mulVec,mul_nonsing_inv T.A T.det_ne_zero.isUnit,one_mulVec,mulVec_smul,block] using congrArg (T.A.mulVec ·) eqn
  have ux := liftBlock x F.left l left
  have vy := liftBlock y F.right r right
  let ev := eval₂Hom (Int.castRingHom ℂ) z
  have liftInt (u : Fin 5 → MvPolynomial (Fin 2) ℤ) (f : Fin 5 → MvPolynomial (Fin 2) ℂ) (g : ℂ)
      (lift : ∀ i,map (Int.castRingHom ℂ) (u i)=C g*f i) :
      T.A.mulVec (fun i => ev (u i))=g • block f z := by
    have vals (i) : ev (u i)=g*eval z (f i) := by
      change eval₂ _ _ _=_
      rw [eval₂_eq_eval_map,lift,map_mul,eval_C]
    rw [show (fun i => ev (u i))=g • (fun i => eval z (f i)) from funext vals,mulVec_smul]
  obtain ⟨w,sum,funct⟩ := curveEmbeddingFunctional T ℓ
  have fact (i) : (block F.left z i)^2*block F.right z i=(block F.left z 0)^2*block F.right z 0 := by
    have e := inf i
    rw [ux,vy] at e
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow] at e
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nl) nr)
    linear_combination e
  have zero := curveComplexDenominator T ℓ U V w funct z
  change ev (curveParameterDenominator T ℓ U V)=_ at zero
  rw [liftInt U F.left h fl,liftInt V F.right k fr] at zero
  have gone : ev (curveParameterDenominator T ℓ U V)=0 := by
    rw [zero]
    calc
      _ = ∑ i,w i*(h^2*k*((block F.left z 0)^2*block F.right z 0)) := by
        apply sum_congr rfl; intro i _
        simp only [Pi.smul_apply,smul_eq_mul]
        rw [←fact i]; ring
      _ = 0 := by rw [←sum_mul,sum,ann]; simp
  have pc : (c:ℂ)≠0 := Int.cast_ne_zero.mpr nc
  have detC : (p:ℂ)*t-(q:ℂ)*s=1 := by exact_mod_cast det
  have vanish : (p:ℂ)*z 0+(q:ℂ)*z 1=0 := by
    rw [power] at gone
    change eval₂Hom (Int.castRingHom ℂ) z _=0 at gone
    simp only [map_mul,map_pow,map_add,eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom] at gone
    exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp gone |>.resolve_left pc)
  let d := (s:ℂ)*z 0+(t:ℂ)*z 1
  have ident : z=d • root := by
    funext i
    fin_cases i
    · change z 0=((s:ℂ)*z 0+(t:ℂ)*z 1)* -(q:ℂ)
      linear_combination (t:ℂ)*vanish-z 0*detC
    · change z 1=((s:ℂ)*z 0+(t:ℂ)*z 1)*(p:ℂ)
      linear_combination -(s:ℂ)*vanish-z 1*detC
  have nd : d≠0 := by intro eqn; exact nz (by simpa only [eqn,zero_smul] using ident)
  have shift (f : Fin 5 → MvPolynomial (Fin 2) ℂ) (e) (hom : ∀ i,(f i).IsHomogeneous e) :
      block f z=d^e • block f root := by
    dsimp only [block]
    rw [←mulVec_smul]
    congr 1; funext i
    rw [ident,(hom i).eval_smul]
    rfl
  refine ⟨Units.mk0 (l*d^a) (mul_ne_zero nl (pow_ne_zero _ nd)),Units.mk0 (r*d^b) (mul_ne_zero nr (pow_ne_zero _ nd)),?_,?_⟩
  · change x=(l*d^a) • block F.left root
    rw [ux,shift _ a F.left_degree,smul_smul]
  · change y=(r*d^b) • block F.right root
    rw [vy,shift _ b F.right_degree,smul_smul]

end
end SquareFreeQuintic
