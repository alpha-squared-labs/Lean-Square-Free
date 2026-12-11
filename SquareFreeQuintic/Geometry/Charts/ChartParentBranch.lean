/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartGenericCoordinates

/-! Generic branches on Galois-stable parent components. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset IntermediateField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem chartPermutation {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ π : Equiv.Perm (Fin 5), ∀ i t,σ (T.σ i t)=T.σ (π i) t := by
  let e : (K →+* ℂ) ≃ (K →+* ℂ) :=
    ⟨fun f => σ.toRingHom.comp f,fun f => σ.symm.toRingHom.comp f,
      fun f => RingHom.ext fun t => σ.symm_apply_apply (f t),
      fun f => RingHom.ext fun t => σ.apply_symm_apply (f t)⟩
  refine ⟨(T.σ.trans e).trans T.σ.symm,fun i t => ?_⟩
  exact (DFunLike.congr_fun (T.σ.apply_symm_apply (e (T.σ i))) t).symm

private theorem formsAction {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {F : Type*} [Field F] [Algebra ℂ F] (w : Fin 8 → F) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : F ≃+* F)
    (hc : ∀ c,τ (algebraMap ℂ F c)=algebraMap ℂ F (σ c)) (hw : ∀ k,τ (w k)=w k)
    (π : Equiv.Perm (Fin 5)) (emb : ∀ i t,σ (T.σ i t)=T.σ (π i) t)
    (a : Fin 5) (var : Fin 4 → Fin 8) (l i : Fin 5) :
    τ (aeval w (gridChartForms a var (integralGridMatrix T l) i)) =
      aeval w (gridChartForms a var (integralGridMatrix T l) (π i)) := by
  simp only [gridChartForms,map_sum,map_mul,aeval_C,hc]
  apply sum_congr rfl
  intro k _
  change algebraMap ℂ F (σ (T.σ i (T.V (Equiv.swap 0 l k))))*_=
    algebraMap ℂ F (T.σ (π i) (T.V (Equiv.swap 0 l k)))*_
  rw [emb]
  generalize Equiv.swap 0 a k=j
  cases j using Fin.cases <;> simp [hw]

private theorem timeFixed {F : Type*} [Field F] [Algebra ℂ F] (root : Fin 5 → F) (distinct : Function.Injective root)
    (p : Fin 5 → F) (n h : F) (nh : h≠0) (inc : ∀ i,p i=h*(n-root i))
    (τ : F ≃+* F) (π : Equiv.Perm (Fin 5)) (act : ∀ i,τ (p i)=p (π i)) (roots : ∀ i,τ (root i)=root (π i)) :
    τ n=n := by
  have eqn (i) : τ h*(τ n-root (π i))=h*(n-root (π i)) := by
    rw [←inc,←act,inc,map_mul,map_sub,roots]
  have z : (τ h-h)*(root (π 0)-root (π 1))=0 := by linear_combination eqn 1 - eqn 0
  have fixed := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (sub_ne_zero.mpr (distinct.ne (π.injective.ne (by decide : (0:Fin 5)≠1)))))
  have a := eqn 0
  rw [fixed] at a
  exact sub_left_inj.mp (mul_left_cancel₀ nh a)

/-- Construct the geometric branch from normalized conjugates at a parent
generic point. Its arithmetic descent and field generation are derived.
The raw incidence equations have one common nonzero scale in both blocks. -/
theorem gridParentBranch {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hF : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ)
    {F : Type*} [Field F] [Algebra ℂ F] (w : Fin 8 → F) (gen : adjoin ℂ (Set.range w)=⊤)
    (desc : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ τ : F ≃+* F,
      (∀ c,τ (algebraMap ℂ F c)=algebraMap ℂ F (σ c)) ∧ ∀ k,τ (w k)=w k)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5) (n h : F) (nh : h≠0) :
    let x := fun i => aeval w (gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l) i)
    let y := fun i => aeval w (gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r) i)
    (∀ i,x i≠0 ∧ y i≠0) → (∀ i,x i^2*y i=h*(n-algebraMap ℂ F (T.σ i (θ:K)))) →
    ∃ D : Branch F, D.f=f ∧ D.θ=(fun i => T.σ i (θ:K)) ∧ D.n=n ∧
      D.a=(fun i => x i/x 0) ∧ D.b=(fun i => y i/y 0) := by
  intro x y units inc
  let root := fun i => T.σ i (θ:K)
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have inj : Function.Injective root := gridConjugateRootsInjective T θ model ref
  have eqn (i) : f.eval₂ (Int.castRingHom ℂ) (root i)=0 := by
    let ψ := (T.σ i).comp (algebraMap (𝓞 K) K)
    have eq := congrArg ψ (minpoly.aeval ℤ θ)
    rw [rootModel_minpoly model,Polynomial.aeval_def,Polynomial.hom_eval₂] at eq
    have casts : ψ.comp (algebraMap ℤ (𝓞 K))=Int.castRingHom ℂ := Subsingleton.elim ..
    simpa only [casts,map_zero,show ψ θ=root i from rfl] using eq
  let c := algebraMap ℂ F
  refine ⟨⟨f,hF,root,inj,eqn,fun i => x i/x 0,fun i => y i/y 0,n,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun i => ⟨div_ne_zero (units i).1 (units 0).1,div_ne_zero (units i).2 (units 0).2⟩
  · exact ⟨div_self (units 0).1,div_self (units 0).2⟩
  · intro i
    change (n-c (root 0))*(x i/x 0)^2*(y i/y 0)=n-c (root i)
    field_simp [(units 0).1,(units 0).2]
    linear_combination (n-c (root 0))*(inc i) - (n-c (root i))*(inc 0)
  · exact gridChartConjugatesGenerate w gen vars a b _ _ (integralGridMatrixUnit T l) (integralGridMatrixUnit T r)
      (units 0).1 (units 0).2
  · intro σ
    obtain ⟨τ,hc,hw⟩ := desc σ
    obtain ⟨π,emb⟩ := chartPermutation T σ
    have ax (i) : τ (x i)=x (π i) := formsAction T w σ τ hc hw π emb _ _ _ _
    have ay (i) : τ (y i)=y (π i) := formsAction T w σ τ hc hw π emb _ _ _ _
    have fixed := timeFixed (fun i => c (root i)) (c.injective.comp inj) (fun i => x i^2*y i) n h nh inc τ π
      (fun i => by simp only [map_mul,map_pow,ax,ay]) (fun i => (hc _).trans (congrArg c (emb i (θ:K))))
    refine ⟨π,τ,hc,fixed,fun i => ⟨emb i _,?_,?_⟩⟩
    · rw [map_div₀,ax,ax,div_div_div_cancel_right₀ (units 0).1]
    · rw [map_div₀,ay,ay,div_div_div_cancel_right₀ (units 0).2]

end
end SquareFreeQuintic
