/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIntegralBranchCut
public import SquareFreeQuintic.Determinant.Grid.QuinticWindowMinor
import all SquareFreeQuintic.Geometry.Charts.ChartBranchSection
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling

/-! Original affine parent samples on the double cone of their generic branch. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Matrix OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem coneScaleEvaluate {F : Type*} [Field F] [Algebra ℂ F]
    (x y : Fin 5 → F) (u v : F) (P : BiPoly 5) :
    eval (fun t : Bool => if t then v else u) (coneScaleEval x y P) =
      aeval (Sum.elim (fun i => u*x i) (fun i => v*y i)) P := by
  let φ := eval (fun t : Bool => if t then v else u)
  let f : BiPoly 5 →ₐ[ℂ] F := aeval (Sum.elim (fun i => u*x i) (fun i => v*y i))
  have eqn : φ.comp (coneScaleEval x y) = f.toRingHom := by
    apply ringHom_ext
    · intro c
      simp [φ,coneScaleEval,f]
    · intro i
      cases i <;> simp [φ,coneScaleEval,f,mul_comm]
  exact DFunLike.congr_fun eqn P

/-- Every original affine row on the parent ideal gives a point on the
generic branch's double cone after separate normalization of its two
conjugate blocks. The whole image ideal vanishes on this row. -/
theorem gridChartBranchImagePoint {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) (w : Fin 8 → F) (generic : RingHom.ker (aeval w).toRingHom ≤ I)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (p : PrimitiveGridBlock × PrimitiveGridBlock) (ha : p.1.val a≠0) (hb : p.2.val b≠0)
    (U V : Matrix (Fin 5) (Fin 5) ℂ) (u v : F)
    (left : ∀ i, aeval w (gridChartForms a (vars.symm ∘ Sum.inl) U i)=u*D.a i)
    (right : ∀ i, aeval w (gridChartForms b (vars.symm ∘ Sum.inr) V i)=v*D.b i)
    (onParent : ∀ P ∈ I, eval (gridAffineRatios vars a b p) P=0) :
    let x := U.mulVec (fun i => (p.1.val i:ℂ))
    let y := V.mulVec (fun i => (p.2.val i:ℂ))
    x 0≠0 → y 0≠0 →
    Sum.elim (fun i => x i/x 0) (fun i => y i/y 0) ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) := by
  intro x y nx ny P hP
  change coneScaleEval D.a D.b P = 0 at hP
  let z := gridAffineRatios (F := ℂ) vars a b p
  let s : ℂ := (p.1.val a:ℂ)/x 0
  let t : ℂ := (p.2.val b:ℂ)/y 0
  let forms := Sum.elim (fun i => C s*gridChartForms a (vars.symm ∘ Sum.inl) U i)
    (fun i => C t*gridChartForms b (vars.symm ∘ Sum.inr) V i)
  have gen : aeval w ((aeval forms) P) = 0 := by
    rw [comp_aeval_apply]
    have values : (fun i => aeval w (forms i)) =
        Sum.elim (fun i => (algebraMap ℂ F s*u)*D.a i) (fun i => (algebraMap ℂ F t*v)*D.b i) := by
      funext i
      cases i <;> simp [forms,left,right,mul_assoc]
    rw [values,← coneScaleEvaluate,hP,map_zero]
  have specializes : aeval z ((aeval forms) P) = 0 := by
    rw [aeval_eq_eval]
    exact onParent _ (generic gen)
  obtain ⟨atLeft,atRight⟩ := representativeForms vars a b p ha hb U V
  have a₀ : (p.1.val a:ℂ)≠0 := by exact_mod_cast ha
  have b₀ : (p.2.val b:ℂ)≠0 := by exact_mod_cast hb
  have values : (fun i => aeval z (forms i)) = Sum.elim (fun i => x i/x 0) (fun i => y i/y 0) := by
    funext i
    cases i with
    | inl i =>
      change aeval z (C s*gridChartForms a (vars.symm ∘ Sum.inl) U i)=_
      rw [map_mul,aeval_C,Algebra.algebraMap_self_apply,aeval_eq_eval,atLeft]
      change ((p.1.val a:ℂ)/x 0)*(x i/(p.1.val a:ℂ))=x i/x 0
      field_simp [a₀,nx]
    | inr i =>
      change aeval z (C t*gridChartForms b (vars.symm ∘ Sum.inr) V i)=_
      rw [map_mul,aeval_C,Algebra.algebraMap_self_apply,aeval_eq_eval,atRight]
      change ((p.2.val b:ℂ)/y 0)*(y i/(p.2.val b:ℂ))=y i/y 0
      field_simp [b₀,ny]
  rwa [comp_aeval_apply,values] at specializes

/-- The normalized conjugates of the original integral representatives
are exactly the branch samples required by the analytic window cuts. -/
theorem integralGridBranchImagePoint {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime]
    (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I)))
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b l r : Fin 5)
    (p : PrimitiveGridBlock × PrimitiveGridBlock) (ha : p.1.val a≠0) (hb : p.2.val b≠0)
    (u v : FractionRing (MvPolynomial (Fin 8) ℂ ⧸ I))
    (left : ∀ i, aeval (genericPoint I) (gridChartForms a (vars.symm ∘ Sum.inl) (integralGridMatrix T l) i)=u*D.a i)
    (right : ∀ i, aeval (genericPoint I) (gridChartForms b (vars.symm ∘ Sum.inr) (integralGridMatrix T r) i)=v*D.b i)
    (onParent : ∀ P ∈ I, eval (gridAffineRatios vars a b p) P=0)
    (α β : 𝓞 K) (s t : ℤ) (na : α≠0) (nb : β≠0)
    (ra : ∀ i,s*p.1.val i=T.coord α (Equiv.swap 0 l i))
    (rb : ∀ i,t*p.2.val i=T.coord β (Equiv.swap 0 r i)) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    Sum.elim (gridConjugateRatio T ref α) (gridConjugateRatio T ref β) ∈
      zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) := by
  intro ref
  obtain ⟨nx,x⟩ := integralGridPrimitiveRatio T l α p.1 s na ra
  obtain ⟨ny,y⟩ := integralGridPrimitiveRatio T r β p.2 t nb rb
  have h := gridChartBranchImagePoint D I (genericPoint I) (gridParentGeneric I).1.ge
    vars a b p ha hb _ _ u v left right onParent nx ny
  change Sum.elim (fun i => T.σ i (α:K)/T.σ 0 (α:K)) (fun i => T.σ i (β:K)/T.σ 0 (β:K)) ∈ _
  simpa only [x,y] using h

end
end SquareFreeQuintic
