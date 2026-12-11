/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveConstantProjection
public import SquareFreeQuintic.Counting.Patches.ProjectiveResidues

/-! The integral multiples in a fixed cofactor direction. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Use the difference of two integral embeddings and one integral
coordinate to construct the functional on the fixed ring of integers. -/
theorem cofactorIntegralFunctional {K : Type} [Field K] [NumberField K]
    (f : IntPoly) (hd : 3 ≤ f.natDegree) (θ : 𝓞 K) (model : RootModel f θ) :
    ∃ ℓ : 𝓞 K →ₗ[ℤ] ℤ,ℓ 1=0 ∧ ℓ θ≠0 := by
  classical
  obtain ⟨L,_,_,σ,distinct⟩ := cofactorThreeEmbeddings f hd θ model
  let ι (i : Fin 3) := NumberField.RingOfIntegers.mapRingHom (σ i).toRingHom
  let δ : 𝓞 K →ₗ[ℤ] 𝓞 L := (ι 0).toAddMonoidHom.toIntLinearMap-(ι 1).toAddMonoidHom.toIntLinearMap
  have nz : δ θ≠0 := by
    intro zero
    have eqn : ι 0 θ=ι 1 θ := sub_eq_zero.mp zero
    exact (distinct.ne (by decide : (0:Fin 3)≠1)) (congrArg (fun x : 𝓞 L => (x:L)) eqn)
  let B := NumberField.RingOfIntegers.basis L
  obtain ⟨i,coord⟩ : ∃ i,B.repr (δ θ) i≠0 := by
    by_contra! zeros
    apply nz
    apply B.repr.injective
    apply Finsupp.ext
    intro i
    simpa only [map_zero,Finsupp.zero_apply] using zeros i
  refine ⟨(B.coord i).comp δ,?_,coord⟩
  have one : δ 1=0 := by change ι 0 1-ι 1 1=0; simp
  simp [LinearMap.comp_apply,one]

/-- All integral representatives of one projective direction are integer
multiples of one integral representative, chosen before all other points. -/
theorem integralDirectionMultiples {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (ref : 𝓞 K) (nonzero : ref≠0) :
    ∃ base : 𝓞 K,∀ (β : 𝓞 K) (c : ℂ),(∀ i,T.σ i (β:K)=c*T.σ i (ref:K)) →
      ∃ t : ℤ,β=t • base := by
  classical
  have nz : T.coord ref ≠ 0 := by
    intro zero
    apply nonzero
    apply T.B.repr.injective
    apply Finsupp.ext
    intro i
    simpa only [IntegralEmbeddingChart.coord,map_zero,Finsupp.zero_apply,Pi.zero_apply] using congrFun zero i
  obtain ⟨g,_,a,rep⟩ := primitiveGridLift _ nz
  let base := T.B.equivFun.symm a.val
  have values (i) : T.coord base i=a.val i := congrFun (T.B.equivFun.apply_symm_apply a.val) i
  obtain ⟨w,bez⟩ := univ.gcd_eq_sum_mul a.val
  rw [a.property] at bez
  refine ⟨base,?_⟩
  intro β c same
  have h : (fun i => T.σ i (β:K))=c • (fun i => T.σ i (ref:K)) := funext same
  have coord := congrArg (fun v => T.A⁻¹.mulVec v) h
  rw [T.inverse_coordinates β,Matrix.mulVec_smul,T.inverse_coordinates ref] at coord
  have scale (i) : (T.coord β i:ℂ)=(c*g)*(a.val i:ℂ) := by
    simpa only [Pi.smul_apply,smul_eq_mul,rep,Int.cast_mul,mul_assoc] using congrFun coord i
  let t : ℤ := ∑ i,T.coord β i*w i
  have scalar : (t:ℂ)=c*g := by
    have sum : (∑ i,(a.val i:ℂ)*(w i:ℂ))=1 := by exact_mod_cast bez.symm
    simp only [t,Int.cast_sum,Int.cast_mul,scale,mul_assoc,←Finset.mul_sum,sum,mul_one]
  refine ⟨t,T.B.repr.injective ?_⟩
  apply Finsupp.ext
  intro i
  change T.coord β i=T.B.repr (t • base) i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,show T.B.repr base i=a.val i from values i]
  exact_mod_cast (scalar ▸ scale i)

/-- Applying the fixed integral functional to the incidence relation bounds the
scalar uniformly in the input, the direction and the primitive cofactor. -/
theorem cofactorMultipleDivides {K : Type} [Field K] [NumberField K]
    (ℓ : 𝓞 K →ₗ[ℤ] ℤ) (one : ℓ 1=0) (μ n : ℕ) (θ α base : 𝓞 K) (t : ℤ)
    (inc : α^2*(t • base)=(μ:𝓞 K)*((n:𝓞 K)-θ)) : t ∣ (μ:ℤ)*ℓ θ := by
  have eqn : t • (α^2*base)=(μ:ℤ) • ((n:ℤ) • (1:𝓞 K)-θ) := by
    simpa only [zsmul_eq_mul,Int.cast_natCast,mul_one,mul_left_comm,mul_assoc] using inc
  have h := congrArg ℓ eqn
  simp only [map_smul,map_sub,one,smul_eq_mul] at h
  exact ⟨-ℓ (α^2*base),by linarith only [h,mul_neg t (ℓ (α^2*base))]⟩

end
end SquareFreeQuintic
