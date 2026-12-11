/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Sextics.CurveSexticPencil

/-! The incidence pencil in the affine chart of a generic parameter. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- The generic incidence relations recover the actual numerator and
denominator from two pivot products. They hold identically in the
polynomial ring, including at zeros of the denominator. -/
theorem curveSexticGenericPencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (E : RatFunc ℂ ≃ₐ[ℂ] K) (r : RatFunc ℚ) (time : E (TauCeti.ratFuncMapRingHom ℚ ℂ r)=D.n)
    (A B : Fin 5 → ℂ[X]) (s v : K) (ns : s≠0) (nv : v≠0)
    (rows : ∀ k,aeval (E RatFunc.X) (A k)=s*D.a k ∧ aeval (E RatFunc.X) (B k)=v*D.b k) :
    ∃ N H : ℂ[X],(∀ i,A i^2*B i=N-C (D.θ i)*H) ∧
      TauCeti.ratFuncMapRingHom ℚ ℂ r=algebraMap ℂ[X] (RatFunc ℂ) N/algebraMap ℂ[X] (RatFunc ℂ) H := by
  let t := E RatFunc.X
  let f := aeval (R := ℂ) t
  have tr : Transcendental ℂ t := fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff E.toAlgHom E.injective).mp alg)
  have fc (c : ℂ) : f (C c)=algebraMap ℂ K c := aeval_C _ _
  have gen (p : ℂ[X]) : E (algebraMap ℂ[X] (RatFunc ℂ) p)=f p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n c =>
      simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
        show E (RatFunc.C c)=algebraMap ℂ K c from E.commutes _,fc,show f X=t from aeval_X _,t]
  let root (i : Fin 5) := algebraMap ℂ K (D.θ i)
  let G (i : Fin 5) := A i^2*B i
  let k := s^2*v
  have nk : k≠0 := mul_ne_zero (pow_ne_zero _ ns) nv
  have inc (i) : (D.n-root 0)*f (G i)=k*(D.n-root i) := by
    have a := (rows i).1
    have b := (rows i).2
    change f (A i)=_ at a
    change f (B i)=_ at b
    rw [show f (G i)=_ from (by simp only [G,map_mul,map_pow,a,b] : f (G i)=(s*D.a i)^2*(v*D.b i))]
    dsimp only [k,root]
    linear_combination s^2*v*D.incidence i
  have pivot : D.θ 1-D.θ 0≠0 := sub_ne_zero.mpr (D.distinct.ne (by decide))
  have live : root 1-root 0≠0 := by simpa only [root,←map_sub,_root_.map_ne_zero] using pivot
  let H := (G 0-G 1)*C (D.θ 1-D.θ 0)⁻¹
  let N := G 0+C (D.θ 0)*H
  have den : (D.n-root 0)*f H=k := by
    simp only [H,map_mul,map_sub,fc,map_inv₀,root]
    change (D.n-root 0)*((f (G 0)-f (G 1))*(root 1-root 0)⁻¹)=k
    field_simp [live]
    linear_combination inc 0 - inc 1
  have dh : f H≠0 := fun h => nk (den.symm.trans (by rw [h,mul_zero]))
  have dn : D.n-root 0≠0 := fun h => nk (den.symm.trans (by rw [h,zero_mul]))
  have top : f (G 0)=k := by
    simp only [G,map_mul,map_pow,(rows 0).1,(rows 0).2,D.normalized,mul_one,k,f,t]
  have num : f N=D.n*f H := by
    change f (G 0+C (D.θ 0)*H)=_
    rw [map_add f,map_mul f (C (D.θ 0)) H,fc,top,←den]
    dsimp only [root]; ring
  refine ⟨N,H,?_,?_⟩
  · intro i
    apply (transcendental_iff_injective.mp tr)
    change f (G i)=f (N-C (D.θ i)*H)
    rw [map_sub f N _,map_mul f (C (D.θ i)) H,fc,num]
    apply mul_left_cancel₀ dn
    change (D.n-root 0)*f (G i)=(D.n-root 0)*(D.n*f H-root i*f H)
    rw [inc,←den]; ring
  · apply E.injective
    rw [time,map_div₀,gen,gen,num,mul_div_cancel_right₀ _ dh]

end
end SquareFreeQuintic
