/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Charts.ChartBranchSection

/-! The original integral rows, a projective section, and the selected child. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The generic point used for the parent ideal can be taken in its own function field. -/
theorem gridParentGeneric (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] :
    let w := genericPoint I
    I=RingHom.ker (aeval w).toRingHom ∧ IntermediateField.adjoin ℂ (Set.range w)=⊤ ∧
      ∀ σ : ℂ ≃ₐ[ℚ] ℂ, I=I.map (MvPolynomial.mapEquiv (Fin 8) σ.toRingEquiv).toRingHom →
        ∃ τ : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I) ≃+* _,
          (∀ c, τ (algebraMap ℂ _ c)=algebraMap ℂ _ (σ c)) ∧ ∀ k, τ (w k)=w k := by
  let A := MvPolynomial (Fin 8) ℂ ⧸ I
  let F := FractionRing A
  let q := Ideal.Quotient.mkₐ ℂ I
  let j := IsScalarTower.toAlgHom ℂ A F
  intro w
  have eqn : aeval w=j.comp q := aeval_genericPoint I
  refine ⟨Ideal.ext (fun f => (aeval_genericPoint_eq_zero_iff I f).symm),?_,?_⟩
  · let E := IntermediateField.adjoin ℂ (Set.range w)
    have image (x : A) : j x ∈ E := by
      obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
      change (j.comp q) P ∈ E
      rw [←eqn]
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact E.algebraMap_mem c
      | add p r hp hr => rw [map_add]; exact E.add_mem hp hr
      | mul_X p i hp =>
        rw [map_mul,aeval_X]
        exact E.mul_mem hp (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
    apply top_unique
    intro t _
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective A t
    exact E.div_mem (image x) (image y)
  · intro σ stable
    let e := MvPolynomial.mapEquiv (Fin 8) σ.toRingEquiv
    let qσ := Ideal.quotientEquiv I I e stable
    let τ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv qσ
    have action (P : MvPolynomial (Fin 8) ℂ) : τ (j (q P))=j (q (e P)) := by
      change τ (algebraMap A F (Ideal.Quotient.mk I P))=_
      dsimp only [τ]
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      exact congrArg (algebraMap A F) (Ideal.quotientEquiv_mk I I e stable P)
    refine ⟨τ,fun c => ?_,fun k => ?_⟩
    · have coeff (k : ℂ) : j (q (C k))=algebraMap ℂ F k := (j.comp q).commutes k
      change τ (algebraMap ℂ F c)=algebraMap ℂ F (σ c)
      rw [←coeff,←coeff,action]
      simp only [e,MvPolynomial.mapEquiv_apply,map_C]; rfl
    · change τ (j (q (X k)))=j (q (X k))
      simpa only [e,MvPolynomial.mapEquiv_apply,map_X] using action (X k)

/-- The dimension used by the tree is the transcendence degree of the
parent function field used for the window classification. -/
theorem gridParentDimension (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] :
    Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)) = affineDimension I := by
  let A := MvPolynomial (Fin 8) ℂ ⧸ I
  let F := FractionRing A
  change Algebra.trdeg ℂ F = _
  have alg : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  rw [←trdeg_add_eq ℂ A (A := F),trdeg_eq_zero_iff.mpr alg,add_zero]
  exact (hilbert_natDegree_eq_trdeg I (coordinateHilbert I) (coordinateHilbert_eventually I)).symm

/-- Restore the content of a primitive block on every row of the embedding matrix. -/
theorem integralGridPrimitiveValues {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (l : Fin 5) (α : 𝓞 K) (p : PrimitiveGridBlock) (s : ℤ)
    (rep : ∀ i,s*p.val i=T.coord α (Equiv.swap 0 l i)) :
    ∀ i, (s:ℂ)*(integralGridMatrix T l).mulVec (fun k => (p.val k:ℂ)) i=T.σ i (α:K) := by
  intro i
  rw [←congrFun (T.embedding α) i]
  change (s:ℂ)*(∑ k,T.A i (Equiv.swap 0 l k)*(p.val k:ℂ))=∑ k,T.A i k*(T.coord α k:ℂ)
  rw [mul_sum,← Equiv.sum_comp (Equiv.swap 0 l) (fun j => T.A i j*(T.coord α j:ℂ))]
  apply sum_congr rfl
  intro k _
  rw [←rep,Int.cast_mul]; ring

/-- Removing the integer content of a nonzero representative keeps its five
conjugate ratios in exactly the order used to produce the window section. -/
theorem integralGridPrimitiveRatio {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (l : Fin 5) (α : 𝓞 K) (p : PrimitiveGridBlock) (s : ℤ) (nz : α≠0)
    (rep : ∀ i,s*p.val i=T.coord α (Equiv.swap 0 l i)) :
    let x := (integralGridMatrix T l).mulVec (fun k => (p.val k:ℂ))
    x 0≠0 ∧ ∀ i, x i/x 0=T.σ i (α:K)/T.σ 0 (α:K) := by
  intro x
  have raw : ∀ i, (s:ℂ)*x i=T.σ i (α:K) := integralGridPrimitiveValues T l α p s rep
  have nonzero : (s:ℂ)*x 0≠0 := (raw 0).trans_ne ((map_ne_zero _).mpr (by exact_mod_cast nz))
  obtain ⟨hs,hx⟩ := mul_ne_zero_iff.mp nonzero
  exact ⟨hx,fun i => by rw [←raw i,←raw 0]; field_simp⟩

/-- Apply a good-class section to the actual patch kernel. The branch data
specify the generic conjugate coordinates of this parent. The stage columns
must span its prescribed degree, as provided by gridStageColumnFamily. -/
theorem gridChartDropOfIntegralBranch {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {ι : Type*} {d r : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ) (C : GridChartPiece)
    (V : Submodule ℂ (Fin d → ℂ)) (primes : Fin r → Finset ℕ)
    (prime : C.1.IsPrime) (dim : affineDimension C.1≤G.dimension) (bound : affineDegree C.1≤gridTreeDegree G i)
    (hit : onGridPatch G.vars G.a G.b C.1 C.2 (G.dir u))
    (spanStage : ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree≤G.degree i →
      ∃ v, Fintype.linearCombination ℂ (G.columns i C) v=f)
    {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F) (w : Fin 8 → F) (generic : C.1 ≤ RingHom.ker (aeval w).toRingHom)
    (l b : Fin 5) (g h : F) (ng : g≠0) (nh : h≠0)
    (left : ∀ k, aeval w (gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l) k)=g*D.a k)
    (right : ∀ k, aeval w (gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b) k)=h*D.b k)
    (Q : BiPoly 5) {A B : ℕ} (deg : bidegree Q A B) (small : A+B≤G.degree i) (proper : Q∉imageIdeal D (Function.Embedding.refl _))
    (rows : ∀ z∈G.box, onGridPatch G.vars G.a G.b C.1 C.2 (G.dir z) →
      pairedResidueClass (cumulativeBlockPrimes primes i) (G.dir u) (G.dir z) →
      ∃ (α β : 𝓞 K) (s t : ℤ), α≠0 ∧ β≠0 ∧
        (∀ k,s*(G.dir z).1.val k=T.coord α (Equiv.swap 0 l k)) ∧
        (∀ k,t*(G.dir z).2.val k=T.coord β (Equiv.swap 0 b k)) ∧
        eval (Sum.elim (fun k => T.σ k (α:K)/T.σ 0 (α:K)) (fun k => T.σ k (β:K)/T.σ 0 (β:K))) Q=0) :
    let plan := chartTreePlan G
    let W := patchBlockKernel plan u i (some C,V) primes
    let next := patchResidueNext plan u i (some C,V) W
    ∃ q, next.1=some q ∧ gridChartStateAt G (i+1) u next ∧ affineDimension q.1<affineDimension C.1 := by
  let U := integralGridMatrix T l
  let J := integralGridMatrix T b
  let f := gridChartBranchSection G.vars G.a G.b U J Q
  obtain ⟨v,eqn⟩ := spanStage f ((gridChartBranchDegree _ _ _ _ _ Q deg).trans small)
  apply (gridChartDropOfSection G u i C V primes prime dim bound hit f
    (gridChartBranchProper D C.1 w generic _ _ _ U J g h ng nh left right Q deg proper) v
    (by rw [eqn,sub_self]; exact C.1.zero_mem) ?_).2
  intro z hz patch cls
  obtain ⟨α,β,s,t,na,nb,repA,repB,zero⟩ := rows z hz patch cls
  obtain ⟨nx,x⟩ := integralGridPrimitiveRatio T l α (G.dir z).1 s na repA
  obtain ⟨ny,y⟩ := integralGridPrimitiveRatio T b β (G.dir z).2 t nb repB
  apply gridChartBranchZero G.vars G.a G.b (G.dir z) (G.axes z hz).1 (G.axes z hz).2 U J Q deg nx ny
  simpa only [U,J,x,y] using zero

end
end SquareFreeQuintic
