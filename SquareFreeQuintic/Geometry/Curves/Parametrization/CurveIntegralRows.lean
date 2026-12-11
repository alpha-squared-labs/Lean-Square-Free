/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalGraph
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic

/-! The original integral projective parameters and their uniform heights. -/

@[expose] public section
namespace SquareFreeQuintic
open OAI.QuarticPowerFree NumberField Matrix
open scoped NumberField
noncomputable section

/-- A nonzero integral pair admits primitive coordinates of no larger height. -/
theorem curvePrimitiveIntegralPair (x y : ℤ) (live : x≠0 ∨ y≠0) :
    ∃ s t g : ℤ,IsCoprime s t ∧ g≠0 ∧ x=g*s ∧ y=g*t ∧ |(s:ℝ)|≤|(x:ℝ)| ∧ |(t:ℝ)|≤|(y:ℝ)| := by
  obtain ⟨s,t,g,cop,nz,l,r⟩ : ∃ s t g : ℤ,IsCoprime s t ∧ g≠0 ∧ x=g*s ∧ y=g*t := by
    by_cases zero : y=0
    · exact ⟨1,0,x,isCoprime_one_left,live.resolve_right (not_not.mpr zero),by simp,by simp [zero]⟩
    · let q := Rat.divInt x y
      obtain ⟨g,l,r⟩ := Rat.num_den_mk zero (show q=Rat.divInt x y from rfl)
      exact ⟨q.num,q.den,g,Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced),
        fun h => zero (by simpa [h] using r),l,r⟩
  have pos : (1:ℝ)≤|(g:ℝ)| := by
    exact_mod_cast (show (1:ℤ)≤|g| from (Int.add_one_le_iff.mpr (abs_pos.mpr nz)))
  refine ⟨s,t,g,cop,nz,l,r,?_,?_⟩
  · rw [l]; push_cast; rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) pos
  · rw [r]; push_cast; rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) pos

/-- Choose the fixed integral basis chart with the embeddings in exactly
the order supplied by the definition of curvePairs. -/
theorem curveOrderedIntegralChart {L : Type} [Field L] [NumberField L] (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) :
    ∃ T : IntegralEmbeddingChart L 5,∀ i x, T.σ i x=σ i x := by
  classical
  let e := σ.trans (RingHom.equivRatAlgHom L ℂ).symm
  let r := (equivReindex L).symm.trans e.symm
  let B := (RingOfIntegers.basis L).reindex r
  let V := (integralBasis L).reindex r
  refine ⟨⟨e,B,V,?_,?_⟩,fun _ _ => rfl⟩
  · intro j; simp [V,B,Module.Basis.reindex_apply,integralBasis_apply]
  · have eqn : Matrix.of (fun i j => e i (V j))=((basisMatrix L).transpose).reindex e.symm e.symm := by
      ext i j
      simp [V,r,Matrix.reindex_apply,Matrix.submatrix_apply,basisMatrix,canonicalEmbedding.latticeBasis_apply,Function.swap]
    rw [eqn,Matrix.det_reindex_self,Matrix.det_transpose]
    exact det_of_basisMatrix_non_zero L

/-- For each original ordered pair, choose a primitive integral parameter on
the actual degree-one line, including the fibre at infinity. The chart and
height constant are fixed before the moving curve and the dyadic windows. -/
theorem curveOriginalParameterRows {L : Type} [Field L] [NumberField L] (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) :
    ∃ (T : IntegralEmbeddingChart L 5) (E : ℝ),1≤E ∧ (∀ i x,T.σ i x=σ i x) ∧
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      MixedDegrees D 1 d → ∀ right : Bool,(if right then d 1 else d 0)=1 →
      let z := (T.A⁻¹.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)
      ∃ (i j : Fin 5) (e : RatFunc ℂ ≃ₐ[ℂ] K) (c b : Fin 5 → ℂ) (F : Fin 5 → MvPolynomial (Fin 2) ℂ),
      e RatFunc.X=z i/z j ∧ (c i=1 ∧ b i=0 ∧ c j=0 ∧ b j=1) ∧
      (∀ k,(F k).IsHomogeneous (if right then d 0 else d 1)) ∧
      (∀ q : Fin 2 → ℂ,q≠0 → ∃ k,MvPolynomial.eval q (F k)≠0) ∧
      (∀ x y : Fin 5 → ℂ,onBranch D x y →
        let w := T.A⁻¹.mulVec (if right then y else x)
        let v := T.A⁻¹.mulVec (if !right then y else x)
        (w i≠0 ∨ w j≠0) ∧ (∀ k,w k=c k*w i+b k*w j) ∧
          ∃ scale : ℂ,scale≠0 ∧ ∀ k,v k=scale*MvPolynomial.eval ![w i,w j] (F k)) ∧
      ∀ (θ : 𝓞 L) (μ m : ℕ) (A C X P : ℝ),0≤C → 0≤X → 0≤P →
      ∀ u∈curvePairs D σ θ μ m A C X P,
      ∃ (α β : 𝓞 L) (s t g : ℤ),
        α^2*β=(μ:𝓞 L)*((u.1:𝓞 L)-θ) ∧ (Algebra.norm ℤ α).natAbs=u.2*m ∧
        onBranch D (fun i => σ i (α:L)) (fun i => σ i (β:L)) ∧
        IsCoprime s t ∧ g≠0 ∧
        (∀ k, |(T.coord α k:ℝ)| ≤ E*(C*P^(1/5:ℝ)) ∧ |(T.coord β k:ℝ)| ≤ E*(C*(X*P^(-2/5:ℝ)))) ∧
        let w := T.coord (if right then β else α)
        let bound := E*(C*(if right then X*P^(-2/5:ℝ) else P^(1/5:ℝ)))
        |(s:ℝ)| ≤ bound ∧ |(t:ℝ)| ≤ bound ∧ w i=g*s ∧ w j=g*t ∧
        (∀ k,(w k:ℂ)=(g:ℂ)*(c k*(s:ℂ)+b k*(t:ℂ))) ∧
        ∃ scale : ℂ,scale≠0 ∧ ∀ k,(T.coord (if !right then β else α) k:ℂ)=
          scale*MvPolynomial.eval ![(s:ℂ),(t:ℂ)] (F k) := by
  obtain ⟨T,emb⟩ := curveOrderedIntegralChart σ
  obtain ⟨E,one,coord⟩ := T.coordinates_bound
  refine ⟨T,E,one,emb,?_⟩
  intro K _ _ D d mixed right degree z
  have unit : IsUnit T.A⁻¹.det := by rw [det_nonsing_inv,Ring.inverse_eq_inv']; exact T.det_ne_zero.isUnit.inv
  obtain ⟨i,j,e,c,b,h,F,param,axes,rfl,hom,free,points⟩ := curveRationalGraph D d mixed right degree T.A⁻¹ T.A⁻¹ unit unit
  refine ⟨i,j,e,c,b,F,param,axes,hom,free,points,?_⟩
  intro θ μ m A C X P hC hX hP u hu
  obtain ⟨_,_,_,_,_,α,β,eqn,normA,height,pt⟩ := hu
  have l (k) := coord α (C*P^(1/5:ℝ)) (by positivity) (fun h => emb h α ▸ (height h).1.2) k
  have r (k) := coord β (C*(X*P^(-2/5:ℝ))) (by positivity) (fun h => emb h β ▸ (height h).2.2) k
  let w := T.coord (if right then β else α)
  have image := points _ _ pt
  have value (v : 𝓞 L) : T.A⁻¹.mulVec (fun k => σ k (v:L))=fun h => (T.coord v h:ℂ) := by
    simpa only [emb] using T.inverse_coordinates v
  have rel : ((w i:ℂ)≠0 ∨ (w j:ℂ)≠0) ∧ (∀ k,(w k:ℂ)=c k*(w i:ℂ)+b k*(w j:ℂ)) ∧
      ∃ a : ℂ,a≠0 ∧ ∀ k,(T.coord (if !right then β else α) k:ℂ)=
        a*MvPolynomial.eval ![(w i:ℂ),(w j:ℂ)] (F k) := by
    cases right <;> simpa only [w,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,value] using image
  obtain ⟨s,t,g,cop,nz,si,tj,smallS,smallT⟩ := curvePrimitiveIntegralPair (w i) (w j) (by exact_mod_cast rel.1)
  have bound (k) : abs (w k:ℝ) ≤ E*(C*(if right then X*P^(-2/5:ℝ) else P^(1/5:ℝ))) := by
    cases right
    · exact l k
    · exact r k
  refine ⟨α,β,s,t,g,eqn,normA,pt,cop,nz,fun k => ⟨l k,r k⟩,smallS.trans (bound i),smallT.trans (bound j),si,tj,?_,?_⟩
  · intro k
    change (w k:ℂ)=_
    rw [rel.2.1,si,tj]
    push_cast
    ring
  · obtain ⟨a,na,same⟩ := rel.2.2
    have tuple : (![(w i:ℂ),(w j:ℂ)] : Fin 2 → ℂ)=(g:ℂ) • ![(s:ℂ),(t:ℂ)] := by
      funext k
      fin_cases k
      · change (w i:ℂ)=(g:ℂ)*(s:ℂ)
        exact_mod_cast si
      · change (w j:ℂ)=(g:ℂ)*(t:ℂ)
        exact_mod_cast tj
    refine ⟨a*(g:ℂ)^(if right then d 0 else d 1),mul_ne_zero na (pow_ne_zero _ (by exact_mod_cast nz)),?_⟩
    intro k
    rw [same,tuple,(hom k).eval_smul,mul_assoc]

end
end SquareFreeQuintic
