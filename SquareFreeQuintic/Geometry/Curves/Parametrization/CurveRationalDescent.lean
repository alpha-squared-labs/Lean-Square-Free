/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearImage
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveOriginalGraph
public import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.FieldTheory.RatFunc.FixedField

/-! Descent of the input function in a parameter from the original integral
basis. The descent here is on the whole function field. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

variable {F L : Type} [Field F] [Algebra ℂ F] [Field L] [NumberField L]

/-- Changing back from the conjugates to the integral basis removes the row
permutation. The remaining factor is the common projective scalar. -/
theorem curveRawCoordinatesAction (T : IntegralEmbeddingChart L 5)
    (x : Fin 5 → F) (φ : ℂ ≃ₐ[ℚ] ℂ) (τ : F ≃+* F) (π : Equiv.Perm (Fin 5))
    (hc : ∀ c,τ (algebraMap ℂ F c)=algebraMap ℂ F (φ c))
    (emb : ∀ i t,φ (T.σ i t)=T.σ (π i) t)
    (scale : F) (act : ∀ i,τ (x i)=x (π i)/scale) :
    let z := (T.A⁻¹.map (algebraMap ℂ F)).mulVec x
    ∀ j,τ (z j)=z j/scale := by
  intro z
  let M := T.A.map (algebraMap ℂ F)
  let U := T.A⁻¹.map (algebraMap ℂ F)
  have recon : M.mulVec z=x := by
    change M.mulVec (U.mulVec x)=x
    rw [mulVec_mulVec,show M*U=1 by rw [←Matrix.map_mul,Matrix.mul_nonsing_inv T.A (show IsUnit T.A.det from Ne.isUnit T.det_ne_zero)]; simp,one_mulVec]
  have cancel (y : Fin 5 → F) : U.mulVec (M.mulVec y)=y := by
    rw [mulVec_mulVec,show U*M=1 by rw [←Matrix.map_mul,Matrix.nonsing_inv_mul T.A (show IsUnit T.A.det from Ne.isUnit T.det_ne_zero)]; simp,one_mulVec]
  have recover : M.mulVec (fun j => τ (z j))=M.mulVec (fun j => z j/scale) := by
    funext k
    obtain ⟨i,rfl⟩ := π.surjective k
    have eqn := congrArg τ (congrFun recon i)
    change τ (∑ j,M i j*z j)=τ (x i) at eqn
    simp only [map_sum,map_mul,M,Matrix.map_apply,IntegralEmbeddingChart.A,hc,emb,act] at eqn
    change (∑ j,algebraMap ℂ F (T.σ (π i) (T.V j))*τ (z j))=∑ j,M (π i) j*(z j/scale)
    rw [eqn]
    simp_rw [←mul_div_assoc,←Finset.sum_div]
    exact congrArg (·/scale) (congrFun recon (π i)).symm
  have back := congrArg (fun y => U.mulVec y) recover
  simp only [cancel] at back
  exact congrFun back

/-- In any raw left-coordinate parameter, the time function on the original
curve is a rational function over ℚ; this includes curves with few samples. -/
theorem curveRationalInputFunction (T : IntegralEmbeddingChart L 5) (D : Branch F)
    (θ : 𝓞 L) (roots : D.θ=fun i => T.σ i (θ:L)) (model : RootModel D.f θ)
    (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] F)
    (param : e RatFunc.X=(T.A⁻¹.map (algebraMap ℂ F)).mulVec D.a i /
      (T.A⁻¹.map (algebraMap ℂ F)).mulVec D.a j) :
    ∃ r : RatFunc ℚ,e (TauCeti.ratFuncMapRingHom ℚ ℂ r)=D.n := by
  let z := (T.A⁻¹.map (algebraMap ℂ F)).mulVec D.a
  have fixed (φ : ℂ ≃ₐ[ℚ] ℂ) :
      ∃ τ : F ≃+* F,(∀ c,τ (algebraMap ℂ F c)=algebraMap ℂ F (φ c)) ∧
        τ (e RatFunc.X)=e RatFunc.X ∧ τ D.n=D.n := by
    obtain ⟨π,τ,hc,hn,rows⟩ := D.descent φ
    have emb (k : Fin 5) : φ.toAlgHom.comp ((RingHom.equivRatAlgHom L ℂ) (T.σ k))=
        (RingHom.equivRatAlgHom L ℂ) (T.σ (π k)) := by
      apply AlgHom.ext_of_fieldAdjoin_eq_top model.2.2
      rw [Set.eqOn_singleton]
      change φ (T.σ k (θ:L))=T.σ (π k) (θ:L)
      simpa only [roots] using (rows k).1
    have raw := curveRawCoordinatesAction T D.a φ τ π hc (fun k t => DFunLike.congr_fun (emb k) t) _ (fun k => (rows k).2.1)
    refine ⟨τ,hc,?_,hn⟩
    rw [param,map_div₀,raw,raw,div_div_div_cancel_right₀ (D.unitCoords _).1]
  have desc := (e.symm D.n).mem_range_mapRingHom_of_forall_fixed (F := ℚ)
    (S := Set.range (fun φ : ℂ ≃ₐ[ℚ] ℂ => φ.toRingHom))
    (fun c h => (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) c).2
      (fun φ => h φ.toRingHom ⟨φ,rfl⟩))
  obtain ⟨r,hr⟩ := desc (by
    rintro _ ⟨φ,rfl⟩
    obtain ⟨τ,hc,hX,hn⟩ := fixed φ
    let g := RatFunc.mapRingHom (Polynomial.mapRingHom φ.toRingHom)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ φ.injective))
    have commute : e.toRingHom.comp g=τ.toRingHom.comp e.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := ℂ[X])
      intro p
      change e (g (algebraMap ℂ[X] (RatFunc ℂ) p))=τ (e (algebraMap ℂ[X] (RatFunc ℂ) p))
      rw [show g (algebraMap ℂ[X] (RatFunc ℂ) p)=_ from RatFunc.mapRingHom_algebraMap _ _ _]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simpa only [map_add] using congrArg₂ (·+·) hp hq
      | monomial n c =>
        simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.coe_mapRingHom,map_C,map_X,
          RatFunc.algebraMap_C,RatFunc.algebraMap_X,show ∀ c,e (RatFunc.C c)=algebraMap ℂ F c from e.commutes,hc,hX]
        rfl
    apply e.injective
    exact (DFunLike.congr_fun commute (e.symm D.n)).trans (by simp [hn]))
  exact ⟨r,by rw [hr,e.apply_symm_apply]⟩

end
end SquareFreeQuintic
