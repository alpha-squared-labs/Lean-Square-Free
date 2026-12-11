/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Fourfolds.FourfoldWindowMargin
public import SquareFreeQuintic.Counting.Windows.Sections.WindowCellSection
public import SquareFreeQuintic.Determinant.Taylor.TimeLayers.WindowTimeLimit
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection

/-! The four-dimensional cut on one actual cumulative good class. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- A strict threshold on a positive ray gives a common section degree
and starting scale for all moving fourfolds of the same bidegree. The
height envelope bounds the contribution of both original blocks. -/
theorem fourfoldWindowSectionsAt {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l s : ℕ) (pos : 0 < l+s)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h w D ρ H J B : ℝ)
    (wp : 0 < w) (dp : 0 < D) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B) (left right : Fin 5)
    (layers : ∀ k : WindowTimeOrder l s, (k.val:ℝ)+w*fourfoldLayerDegree l s k ≤ D)
    (strict : let t := (b:ℝ)/a
      jointThreshold 4 (fourfoldVolume l s 1 t) h 0 (filtrationMean (fourfoldVolume l s) t) w D < ρ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ hi lo : ℝ, (hi+((b:ℝ)/a)*(5-2*lo))/5 ≤ h →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → ∀ P : BiPoly 5, sectionEquation Z (Function.Embedding.refl _) P l s →
      pairedClassSampleSection T θ Z 4 a b m hi lo w ρ H J B X left right := by
  classical
  let I := Function.Embedding.refl (Fin 5)
  let weights := fourfoldWeights w
  have weightPos (t : Option (Fin 4)) : 0 < weights t := by
    cases t <;> simp [weights,fourfoldWeights,wp]
  let W : Set (BiPoly 5 × ℝ × 𝓞 K) := {v | bidegree v.1 l s ∧ v.1≠0 ∧ 1≤v.2.1 ∧
    ∃ A : ℝ, 0<A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A}
  let R := max 1 (B^2)
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation l s (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters l s (windowCellEquations T σ I 0 W)),
        ∃ e, Finsupp.weight weights e ≤ D ∧ v e≠0 := by
    apply windowTimeLayerLimitOrderOfInterpolation _ _ _ _ R (le_max_left ..)
      wp.le (fourfoldLayerDegree l s) (fun k => Or.inr (fourfoldLayerInterpolation l s k))
      (fun k => by simpa only [sub_zero,mul_one,mul_comm (fourfoldLayerDegree l s k:ℝ)] using layers k)
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨_,_,scale,upper⟩ := windowCellEquationBounds T σ I 0 B le_rfl bp W (fun _ h => h) v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨a,pa,bal⟩ := h₀.2.2.2
    refine ⟨scale,fun i => ⟨?_,upper i⟩⟩
    change 1/R ≤ ‖gridConjugateRatio T σ v₀.2.2 (I i.succ)‖
    exact (one_div_le_one_div_of_le (sq_pos_of_pos bp) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B a bp pa bal (I i.succ)).1)
  have diff : (0:Fin 5) ≠ 1 := by decide
  choose charts sample using fun σ => windowEquationSamples T σ B bp left right I 1 θ l s w 0 D R
    (le_max_left ..) _ (windowCellEquationBounds T σ I 0 B le_rfl bp W (fun _ h => h))
    ((gridConjugateRootsInjective T θ model σ).ne (I.injective.ne diff.symm)) (contact σ)
  let rootSize := ∑ i, ‖T.σ i (θ:K)‖
  have rootBound (σ : gridCoefficientField K →+* ℂ) : ‖σ (gridFieldEmbeddings T 0 (θ:K))‖ ≤ rootSize := by
    obtain ⟨π,emb⟩ := gridFieldPermutation T σ
    rw [emb]
    exact single_le_sum (f := fun i => ‖T.σ i (θ:K)‖) (fun i _ => norm_nonneg _) (mem_univ (π 0))
  filter_upwards [fourfoldWindowFiniteBudgetAt.{u} l s pos a b ha hb h w D ρ wp dp strict] with m finite
  obtain ⟨δ,gap,budget⟩ := finite
  let A := m*a
  let C := m*b
  let L := fourfoldHilbertCount l s A C
  have cut := pairedWindowRelationCut (r := 4) (A := A) (B := C) (ℓ := L) (d := 4)
    (by decide) T θ model left right I rfl 1 diff D dp weights weightPos 1 one_pos charts H J δ hp jp gap
  filter_upwards [cut,eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*rootSize)] with
    X vanish hX large hi lo heightCap F _ _ Z roots P eqn S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
    n α β inputs axes cells points heights c g repA repB
  have live : P ≠ 0 := fun zero => eqn.2.1 (zero ▸ Ideal.zero_mem _)
  obtain ⟨a₀,j₀,pa,_,bal⟩ := bal₀.2
  have member : (P,X,α₀) ∈ W := ⟨eqn.1,live,hX,a₀,pa,fun i => (bal i).1⟩
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  have samples (σ : gridCoefficientField K →+* ℂ) : windowRelationSample (charts σ) left right X 0 α β := by
    obtain ⟨_,_,_,_,outside,values⟩ := windowConjugateEquation T Z θ roots I P eqn σ
    have big : 2*‖σ (gridFieldEmbeddings T 0 (θ:K))‖ < X :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rootBound σ) (by norm_num)) large
    apply sample σ X M μ hX mesh n α β n₀ α₀ β₀ ax bx (big.trans_le hx₀) bal₀ axes
      (fun i => ⟨big.trans_le (inputs i).1,inputs i⟩) cells (map (gridComplexExtension σ).toRingHom P)
      ⟨(P,X,α₀),member,rfl⟩ outside
    intro i
    rw [values,projectedSectionAtPoint Z I P eqn _ _ (points i),map_zero]
  have rd (i : Fin 5) : Z.θ i = ref (gridFieldEmbeddings T i (θ:K)) := roots i
  obtain ⟨E,sub,ind,_,card,_,_,_⟩ := branchFilteredSectionBasis Z I 0 1 diff A C
  have length : L = biHilbert Z.a Z.b A C := fourfoldHilbertCount_branch Z eqn A C
  change E.card = biHilbert Z.a Z.b A C at card
  let idx : Fin L ≃ E := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe,card,length])).symm
  let e (i : Fin L) := (idx i).val
  have menu (i : Fin L) : e i ∈ filteredSectionMenu 5 A C := sub (idx i).property
  have nonempty : 0 < L := by
    have baseSize : biHilbert Z.a Z.b 0 0 = 1 := by
      rw [biHilbert,biMonomialSpanPowers,pow_zero,pow_zero,one_mul,Submodule.one_eq_span,finrank_span_singleton one_ne_zero]
    have upper := branchBiHilbertMono Z (Nat.zero_le A) (Nat.zero_le C)
    rw [baseSize,←length] at upper
    exact upper
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have nz (a : 𝓞 K) (h : 0 < ‖τ (a:K)‖) : a ≠ 0 := by rintro rfl; simp at h
  let lift : Fin 1 → Fin 0 → Fin 5 := fun _ => Fin.elim0
  let label : Fin L → Fin 1 := fun _ => 0
  have lin := ind.comp idx idx.injective
  have ht : ((A+(1-1):ℕ):ℝ)*(hi/5)+((C+(1-1):ℕ):ℝ)*((5-2*lo)/5) =
      (A:ℝ)*((hi+((b:ℝ)/a)*(5-2*lo))/5) := by
    have ap : (a:ℝ) ≠ 0 := by positivity
    simp only [Nat.sub_self,Nat.add_zero,A,C,Nat.cast_mul]
    field_simp
  have estimate : (L:ℝ)*(((A+(1-1):ℕ):ℝ)*(hi/5)+((C+(1-1):ℕ):ℝ)*((5-2*lo)/5)) -
      pairedWindowSaving 1 L (∑ i,(e i).1.val) 0 D weights+δ ≤ ρ*monomialWeight 4 L := by
    rw [ht]
    have save : pairedWindowSaving 1 L (∑ i,(e i).1.val) 0 D weights =
        pairedWindowSaving 1 L 0 0 D weights := by simp [pairedWindowSaving]
    have height := mul_le_mul_of_nonneg_left heightCap
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg A))
    rw [save]
    rw [← mul_assoc]
    linarith only [height,budget F Z P eqn]
  obtain ⟨Q,deg,outside,zeros⟩ := integralWindowSectionCut T θ model ref Z rd nonempty left right I 0 1 diff e menu
    (lift ∘ label) (lift ∘ label) pts c g α β (fun i => nz _ (heights i τ).1)
    (fun i => nz _ (heights i τ).2.1) repA repB
    (by simpa only [Fintype.prod_empty,one_mul,mul_one,Function.comp_def,e] using lin) (by
      intro pick
      have regularPick (p : ℕ) (pS : p ∈ S) : letI : Fact p.Prime := ⟨prime p pS⟩
          goodGridResidue (r := 4) (k := 4) p base (pts ∘ pick) := by
        let : Fact p.Prime := ⟨prime p pS⟩
        obtain ⟨vars,ax,bx,G,na,nb,z,jac,rows⟩ := regular p pS
        exact ⟨vars,ax,bx,G,na,nb,z,jac,fun i => rows (pick i)⟩
      exact vanish S prime lo hi 0 ρ prod e menu estimate base (pts ∘ pick)
        (fun i => same (pick i)) regularPick lift lift label (c ∘ pick) (g ∘ pick) (α ∘ pick) (β ∘ pick)
        (fun i => repA (pick i)) (fun i => repB (pick i)) (fun i => heights (pick i))
        (fun σ => windowRelationSampleReindex (charts σ) (samples σ) pick))
  exact ⟨Q,by simpa only [Nat.add_zero] using deg,outside,zeros⟩

/-- The two original coordinate heights combine to one half on the
half ray, uniformly in the dyadic parameter. -/
theorem fourfoldWindowSections {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (l s : ℕ) (pos : 0 < l+s)
    (H J B : ℝ) (hp : 0 < H) (jp : 0 < J) (bp : 0 < B) (left right : Fin 5) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ η : ℝ,
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → ∀ P : BiPoly 5, sectionEquation Z (Function.Embedding.refl _) P l s →
      pairedClassSampleSection T θ Z 4 2 1 m η η 0.15605 0.061 H J B X left right := by
  obtain ⟨dp,strict⟩ := fourfoldWindowThreshold l s pos (filtrationMean (fourfoldVolume l s) (1/2))
  filter_upwards [fourfoldWindowSectionsAt.{u} T θ model l s pos 2 1 (by decide) (by decide) (1/2) 0.15605
    (fourfoldContactBound l s) 0.061 H J B (by norm_num) dp hp jp bp left right (fourfoldLayerWeight l s)
    (by simpa using strict)] with m ready
  filter_upwards [ready] with X cut η
  exact cut η η (le_of_eq (by push_cast; ring))

end
end SquareFreeQuintic
