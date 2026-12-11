/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalDescent

/-! Descent of the two projective coordinate blocks at a unique point at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

variable {F L : Type} [Field F] [Algebra ℂ F] [Field L] [NumberField L]

private theorem conjugatePoint (D : Branch F) (φ : ℂ ≃ₐ[ℚ] ℂ) (τ : F ≃+* F) (π : Equiv.Perm (Fin 5))
    (hc : ∀ c,τ (algebraMap ℂ F c)=algebraMap ℂ F (φ c))
    (ha : ∀ i,τ (D.a i)=D.a (π i)/D.a (π 0)) (hb : ∀ i,τ (D.b i)=D.b (π i)/D.b (π 0))
    (x y : Fin 5 → ℂ) (pt : onBranch D x y) :
    onBranch D (fun i => φ (x (π.symm i))) (fun i => φ (y (π.symm i))) := by
  let g := conjugateBiSection φ.toRingEquiv π.symm
  let I := imageIdeal D (Function.Embedding.refl _)
  have stab : I.map g.toRingHom=I := by
    have h := branchImageIdealTransport D (Function.Embedding.refl _) π φ.toRingEquiv τ π.symm hc ha hb
    have eqn : π.symm.toEmbedding.trans ((Function.Embedding.refl _).trans π.toEmbedding)=Function.Embedding.refl _ :=
      Function.Embedding.ext (fun k => π.apply_symm_apply k)
    rwa [eqn] at h
  let w := Sum.elim (fun i => φ (x (π.symm i))) (fun i => φ (y (π.symm i)))
  have ev : (eval w).comp g.toRingHom=φ.toRingHom.comp (eval (Sum.elim x y)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [g,conjugateBiSection]
    · intro j; cases j <;> simp [w,g,conjugateBiSection]
  have live (a : Fin 5 → ℂ) (nz : a≠0) : (fun i => φ (a (π.symm i)))≠0 := by
    intro bad; apply nz; funext i
    simpa only [π.symm_apply_apply,map_eq_zero,Pi.zero_apply] using congrFun bad (π i)
  refine ⟨live x pt.1,live y pt.2.1,?_⟩
  intro P hP
  change P∈I at hP
  rw [←stab,Ideal.mem_map_iff_of_surjective g.toRingHom g.surjective] at hP
  obtain ⟨q,hq,rfl⟩ := hP
  exact (DFunLike.congr_fun ev q).trans (by simp [pt.2.2 q hq])

/-- Each block at the unique boundary point is a nonzero scalar multiple of the
embeddings of a nonzero number-field element for that block. All five coordinates
in each block are consequently nonzero. -/
theorem curveSingleInfinityRationalDirections (T : IntegralEmbeddingChart L 5) (D : Branch F)
    (θ : 𝓞 L) (roots : D.θ=fun i => T.σ i (θ:L)) (model : RootModel D.f θ)
    (pole : uniqueInfinity D) (x y : Fin 5 → ℂ) (pt : onBranch D x y)
    (eqn : ∀ i,x i^2*y i=x 0^2*y 0) :
    (∃ (a : L) (l : ℂ),a≠0 ∧ l≠0 ∧ ∀ k,x k=l*T.σ k a) ∧
    (∃ (b : L) (r : ℂ),b≠0 ∧ r≠0 ∧ ∀ k,y k=r*T.σ k b) := by
  classical
  obtain ⟨x₀,y₀,_,_,unique⟩ := pole
  obtain ⟨ux,uy,base⟩ := unique x y pt eqn
  have action (φ : ℂ ≃ₐ[ℚ] ℂ) : ∃ (π : Equiv.Perm (Fin 5)) (l r : ℂ),l≠0 ∧ r≠0 ∧
      (∀ i t,φ (T.σ i t)=T.σ (π i) t) ∧
      (∀ i,φ (x i)=x (π i)/l) ∧ (∀ i,φ (y i)=y (π i)/r) := by
    obtain ⟨π,τ,hc,_,rows⟩ := D.descent φ
    have emb (i : Fin 5) : φ.toAlgHom.comp ((RingHom.equivRatAlgHom L ℂ) (T.σ i))=
        (RingHom.equivRatAlgHom L ℂ) (T.σ (π i)) := by
      apply AlgHom.ext_of_fieldAdjoin_eq_top model.2.2
      rw [Set.eqOn_singleton]
      change φ (T.σ i (θ:L))=T.σ (π i) (θ:L)
      simpa only [roots] using (rows i).1
    have conj := conjugatePoint D φ τ π hc (fun k => (rows k).2.1) (fun k => (rows k).2.2) x y pt
    have bd (k : Fin 5) : φ (x (π.symm k))^2*φ (y (π.symm k))=φ (x (π.symm 0))^2*φ (y (π.symm 0)) := by
      rw [←map_pow,←map_mul,←map_pow,←map_mul,eqn (π.symm k),eqn (π.symm 0)]
    obtain ⟨u,v,images⟩ := unique _ _ conj bd
    refine ⟨π,(ux:ℂ)/u,(uy:ℂ)/v,div_ne_zero ux.ne_zero u.ne_zero,div_ne_zero uy.ne_zero v.ne_zero,
      fun i t => DFunLike.congr_fun (emb i) t,?_,?_⟩
    · intro i
      have im := (images (π i)).1
      simp only [π.symm_apply_apply] at im
      rw [im,(base (π i)).1]; field_simp
    · intro i
      have im := (images (π i)).2
      simp only [π.symm_apply_apply] at im
      rw [im,(base (π i)).2]; field_simp
  have direction (w : Fin 5 → ℂ) (nw : w≠0)
      (act : ∀ φ : ℂ ≃ₐ[ℚ] ℂ, ∃ (π : Equiv.Perm (Fin 5)) (l : ℂ),l≠0 ∧
        (∀ i t,φ (T.σ i t)=T.σ (π i) t) ∧ ∀ i,φ (w i)=w (π i)/l) :
      ∃ (a : L) (s : ℂ),a≠0 ∧ s≠0 ∧ ∀ k,w k=s*T.σ k a := by
    let z := T.A⁻¹.mulVec w
    have back : T.A.mulVec z=w := by
      rw [show T.A.mulVec z=(T.A*T.A⁻¹).mulVec w from mulVec_mulVec ..,
        Matrix.mul_nonsing_inv T.A (show IsUnit T.A.det from Ne.isUnit T.det_ne_zero),one_mulVec]
    obtain ⟨j,nj⟩ : ∃ j,z j≠0 := by
      by_contra! bad
      exact nw (back.symm.trans (by rw [show z=0 from funext bad,mulVec_zero]))
    have rational (k) : ∃ q : ℚ,(q:ℂ)=z k/z j := by
      apply (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) _).2
      intro φ
      obtain ⟨π,l,nl,emb,scale⟩ := act φ
      have raw := curveRawCoordinatesAction T w φ φ.toRingEquiv π (fun _ => rfl) emb l scale
      have h (i) : φ (z i)=z i/l := by simpa [z] using raw i
      rw [map_div₀,h,h,div_div_div_cancel_right₀ nl]
    choose q hq using rational
    let a : L := ∑ k,q k • T.V k
    have rep (i) : w i=z j*T.σ i a := by
      rw [←back]
      change (∑ k,T.σ i (T.V k)*z k)=z j*T.σ i a
      rw [show T.σ i a=∑ k,(q k:ℂ)*T.σ i (T.V k) by simp [a,Algebra.smul_def],Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hq]; field_simp
    refine ⟨a,z j,fun h => nw (funext fun i => by simp [rep i,h]),nj,rep⟩
  constructor
  · apply direction x pt.1; intro φ
    obtain ⟨π,l,r,nl,_,emb,left,_⟩ := action φ
    exact ⟨π,l,nl,emb,left⟩
  · apply direction y pt.2.1; intro φ
    obtain ⟨π,l,r,_,nr,emb,_,right⟩ := action φ
    exact ⟨π,r,nr,emb,right⟩

end
end SquareFreeQuintic
