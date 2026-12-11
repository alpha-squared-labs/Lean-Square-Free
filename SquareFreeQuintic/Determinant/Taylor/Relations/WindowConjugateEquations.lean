/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowEquationChart
public import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The same projection degree is available at every conjugate, including
nonbirational projections. The two quotient fields are compared over the
semilinearly transported ratio field. -/
theorem pairedFieldConjugateDegree {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F) {h : ℕ}
    (I : Fin h ↪ Fin 5) (π : Equiv.Perm (Fin 5)) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : F ≃+* F)
    (hc : ∀ c, τ (algebraMap ℂ F c) = algebraMap ℂ F (σ c))
    (ha : ∀ i, τ (Z.a i) = Z.a (π i)/Z.a (π 0)) (hb : ∀ i, τ (Z.b i) = Z.b (π i)/Z.b (π 0)) :
    Module.finrank (pairedField Z I) F = Module.finrank (pairedField Z (I.trans π.toEmbedding)) F := by
  let E := pairedField Z I
  let J := I.trans π.toEmbedding
  let V := pairedField Z J
  have ratio (x : Fin 5 → F) (row : ∀ i, τ (x i) = x (π i)/x (π 0)) (nz : x (π 0) ≠ 0) (i j : Fin h) :
      τ (x (I i)/x (I j)) = x (J i)/x (J j) := by rw [map_div₀,row,row,div_div_div_cancel_right₀ nz]; rfl
  let pull : IntermediateField ℂ F := { V.toSubfield.comap τ.toRingHom with
    algebraMap_mem' := fun c => by change τ _ ∈ V; rw [hc]; exact V.algebraMap_mem _ }
  let push : IntermediateField ℂ F := { E.toSubfield.map τ.toRingHom with
    algebraMap_mem' := fun c => ⟨algebraMap ℂ F (σ.symm c),E.algebraMap_mem _,by simp [hc]⟩ }
  have forth : E ≤ pull := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · change τ _ ∈ V
      rw [ratio _ ha (Z.unitCoords _).1]
      exact IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,j,rfl⟩)
    · change τ _ ∈ V
      rw [ratio _ hb (Z.unitCoords _).2]
      exact IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,j,rfl⟩)
  have back : V ≤ push := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
    · exact ⟨_,IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,j,rfl⟩),ratio _ ha (Z.unitCoords _).1 i j⟩
    · exact ⟨_,IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,j,rfl⟩),ratio _ hb (Z.unitCoords _).2 i j⟩
  let e : E ≃+* V := {
    toFun := fun x => ⟨τ x,forth x.property⟩
    invFun := fun y => ⟨τ.symm y,by obtain ⟨x,hx,eqn⟩ := back y.property; exact (τ.symm_apply_eq.mpr eqn.symm) ▸ hx⟩
    left_inv := fun x => Subtype.ext (τ.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (τ.apply_symm_apply y)
    map_mul' := fun x y => Subtype.ext (map_mul τ _ _)
    map_add' := fun x y => Subtype.ext (map_add τ _ _) }
  exact Algebra.finrank_eq_of_equiv_equiv e τ rfl

/-- Choose the extension once per embedding, before the branch or equation. -/
def gridComplexExtension {K : Type} [Field K] [NumberField K] (σ : gridCoefficientField K →+* ℂ) : ℂ ≃ₐ[ℚ] ℂ :=
  (IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic
    (IntermediateField.normalClosure ℚ K ℂ) (RingHom.equivRatAlgHom _ _ σ)).choose

theorem gridComplexExtension_apply {K : Type} [Field K] [NumberField K] (σ : gridCoefficientField K →+* ℂ)
    (x : gridCoefficientField K) : gridComplexExtension σ (x:ℂ) = σ x :=
  (IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic
    (IntermediateField.normalClosure ℚ K ℂ) (RingHom.equivRatAlgHom _ _ σ)).choose_spec x

/-- At any embedding of the normal closure, a single original projected
equation supplies a conjugate equation of the same bidegree and field
degree. Its zero set contains the actual conjugate sample if the original
equation contains the original sample. The automorphism acts on coefficients
and values; it is never applied to an archimedean estimate. -/
theorem windowConjugateEquation {K : Type} [Field K] [NumberField K] {F : Type*} [Field F] [Algebra ℂ F]
    (T : IntegralEmbeddingChart K 5) (Z : Branch F) (θ : 𝓞 K) (roots : ∀ i, Z.θ i = T.σ i (θ:K))
    {h l s : ℕ} (I : Fin h ↪ Fin 5) (P : BiPoly h) (rel : sectionEquation Z I P l s)
    (σ : gridCoefficientField K →+* ℂ) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let embRoots := fun i => σ (gridFieldEmbeddings T i (θ:K))
    let g := gridComplexExtension σ
    ∃ π : Equiv.Perm (Fin 5), (∀ i, Z.θ (π i) = embRoots i) ∧
      sectionEquation Z (I.trans π.toEmbedding) (map g.toRingHom P) l s ∧
      Module.finrank (pairedField Z I) F = Module.finrank (pairedField Z (I.trans π.toEmbedding)) F ∧
      map g.toRingHom P ∉ ambientIdeal embRoots I ∧
      ∀ α β : 𝓞 K, eval (Sum.elim (gridConjugateRatio T σ α ∘ I) (gridConjugateRatio T σ β ∘ I)) (map g.toRingHom P) =
        g (eval (Sum.elim (gridConjugateRatio T ref α ∘ I) (gridConjugateRatio T ref β ∘ I)) P) := by
  intro ref embRoots g
  have agrees (x : gridCoefficientField K) : g (x:ℂ) = σ x := gridComplexExtension_apply σ x
  obtain ⟨π,τ,hc,_,rows⟩ := Z.descent g
  have ra i x : g (T.σ i x) = σ (gridFieldEmbeddings T i x) := agrees (gridFieldEmbeddings T i x)
  have co i : Z.θ (π i) = embRoots i := (rows i).1.symm.trans ((congrArg g (roots i)).trans (ra i _))
  have sec := conjugateSectionEquation Z I P rel π (Equiv.refl _) g τ hc (fun i => (rows i).1)
    (fun i => (rows i).2.1) (fun i => (rows i).2.2)
  have pol : conjugateBiSection g.toRingEquiv (Equiv.refl _) P = map g.toRingHom P := by
    change rename (fun i => (Equiv.sumCongr (Equiv.refl _).symm (Equiv.refl _).symm) i) _ = _
    have perm : (fun i : Fin h ⊕ Fin h => (Equiv.sumCongr (Equiv.refl _).symm (Equiv.refl _).symm) i) = id := by
      funext i; cases i <;> rfl
    rw [perm,rename_id_apply]
    rfl
  rw [pol] at sec
  have actual : sectionEquation Z (I.trans π.toEmbedding) (map g.toRingHom P) l s := sec
  have ideals : ambientIdeal Z.θ (I.trans π.toEmbedding) = ambientIdeal embRoots I := by
    simp only [ambientIdeal,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,co]
  refine ⟨π,co,actual,pairedFieldConjugateDegree Z I π g τ hc (fun i => (rows i).2.1) (fun i => (rows i).2.2),
    ideals ▸ actual.2.1,?_⟩
  intro α β
  have ratios (a : 𝓞 K) (i) : g (gridConjugateRatio T ref a i) = gridConjugateRatio T σ a i := by
    unfold gridConjugateRatio
    rw [map_div₀]
    exact congrArg₂ (·/·) (agrees _) (agrees _)
  rw [show g (eval _ P) = g.toRingHom (eval _ P) from rfl,map_eval]
  congr 1
  apply congrArg (MvPolynomial.eval (R := ℂ))
  funext i
  cases i with
  | inl i => exact (ratios α _).symm
  | inr i => exact (ratios β _).symm

end
end SquareFreeQuintic
