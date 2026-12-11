/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveOriginalGraph

/-! Integral parameter rows retaining both factors of the sampled cell. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A linear left projection supplies a primitive row for every specified
pair of integral factors. This keeps the two blocks in the original cell. -/
theorem curveShortClassRows {K L : Type} [Field K] [Algebra ℂ K] [Field L] [NumberField L]
    (T : IntegralEmbeddingChart L 5) (D : Branch K) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) (linear : d 0=1) :
    ∃ F : CurveParameterForms 1 (d 1),∀ (θ : 𝓞 L) (μ m : ℕ) (w : ℕ×ℕ) (α β : 𝓞 L) (H : ℝ),
      α^2*β=(μ:𝓞 L)*((w.1:𝓞 L)-θ) → (Algebra.norm ℤ α).natAbs=w.2*m →
      onBranch D (fun i => T.σ i (α:L)) (fun i => T.σ i (β:L)) →
      (∀ i,|(T.coord α i:ℝ)|≤H ∧ |(T.coord β i:ℝ)|≤H) →
      ∃ row : CurveParameterRow T θ μ m F H w,row.α=α ∧ row.β=β := by
  have unit : IsUnit T.A⁻¹.det := by rw [det_nonsing_inv,Ring.inverse_eq_inv']; exact T.det_ne_zero.isUnit.inv
  obtain ⟨i,j,e,c,b,h,B,_,axes,rfl,hom,free,points⟩ := curveRationalGraph D d mixed false linear T.A⁻¹ T.A⁻¹ unit unit
  let A (k : Fin 5) : MvPolynomial (Fin 2) ℂ := C (c k)*X 0+C (b k)*X 1
  have value (z : Fin 2 → ℂ) (k) : eval z (A k)=c k*z 0+b k*z 1 := by simp [A]
  let F : CurveParameterForms 1 (d 1) := {
    left := A, right := B, left_degree := fun k => ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul _).add ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul _),
    right_degree := hom, right_free := free, left_free := by
      intro z nz
      by_contra! zero
      have s := zero i
      have t := zero j
      simp only [value,axes.1,axes.2.1,axes.2.2.1,axes.2.2.2,one_mul,zero_mul,add_zero,zero_add] at s t
      exact nz (funext fun k => by fin_cases k <;> assumption) }
  refine ⟨F,?_⟩
  intro θ μ m w α β H inc norm pt height
  have rel := points _ _ pt
  simp only [Bool.not_false,Bool.false_eq_true,ite_false,ite_true,T.inverse_coordinates] at rel
  obtain ⟨s,t,g,prim,ng,si,tj,hs,ht⟩ := curvePrimitiveIntegralPair _ _ (by exact_mod_cast rel.1)
  obtain ⟨a,na,right⟩ := rel.2.2
  have tuple : (![(T.coord α i:ℂ),(T.coord α j:ℂ)] : Fin 2 → ℂ)=(g:ℂ) • ![(s:ℂ),(t:ℂ)] := by
    funext k
    fin_cases k
    · change (T.coord α i:ℂ)=(g:ℂ)*(s:ℂ)
      exact_mod_cast si
    · change (T.coord α j:ℂ)=(g:ℂ)*(t:ℂ)
      exact_mod_cast tj
  have gc : (g:ℂ)≠0 := by exact_mod_cast ng
  refine ⟨{ α:=α, β:=β, s:=s, t:=t, cA:=(g:ℂ), cB:=a*(g:ℂ)^(d 1),
            primitive:=prim, scaleA:=gc, scaleB:=mul_ne_zero na (pow_ne_zero _ gc),
            incidence:=inc, normA:=norm, parameter_bound:=⟨hs.trans (height i).1,ht.trans (height j).1⟩,
            coord_bound:=height, left:=?_, right:=?_ },rfl,rfl⟩
  · intro k
    change (T.coord α k:ℂ)=_*eval _ (A k)
    rw [value,rel.2.1 k,si,tj]
    push_cast
    ring
  · intro k
    change (T.coord β k:ℂ)=_*eval _ (B k)
    rw [right k,tuple,(hom k).eval_smul,mul_assoc]; rfl

end
end SquareFreeQuintic
