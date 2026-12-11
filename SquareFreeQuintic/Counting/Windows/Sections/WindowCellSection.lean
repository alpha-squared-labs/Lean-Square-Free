/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowConjugateEquations
public import SquareFreeQuintic.Counting.Windows.Sections.PairedWindowSection

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- Map the actual original equation, scale X and integral grid center
to the conjugate data. All three entries come from the same cell. -/
def windowCellEquations {K : Type} [Field K] [NumberField K] {h : ℕ} (T : IntegralEmbeddingChart K 5)
    (σ : gridCoefficientField K →+* ℂ) (I : Fin (h+1) ↪ Fin 5) (ξ : ℝ)
    (W : Set (BiPoly (h+1) × ℝ × 𝓞 K)) : Set (BiPoly (h+1) × ℂ × (Fin h → ℂ)) :=
  (fun v => (map (gridComplexExtension σ).toRingHom v.1,((v.2.1^(-ξ):ℝ):ℂ),
    fun i => gridConjugateRatio T σ v.2.2 (I i.succ))) '' W

/-- The center stays in the same fixed annulus at every conjugate embedding. -/
theorem balancedConjugateRatioBounds {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (σ : gridCoefficientField K →+* ℂ) (a : 𝓞 K) (B A : ℝ) (hB : 0 < B) (ha : 0 < A)
    (bal : ∀ i, comparable B ‖T.σ i (a:K)‖ A) (i : Fin 5) :
    (B^2)⁻¹ ≤ ‖gridConjugateRatio T σ a i‖ ∧ ‖gridConjugateRatio T σ a i‖ ≤ B^2 := by
  obtain ⟨π,emb⟩ := gridFieldPermutation T σ
  rw [gridConjugateRatio,emb,emb,norm_div]
  have bound (j k : Fin 5) : ‖T.σ j (a:K)‖ ≤ B^2*‖T.σ k (a:K)‖ := by
    have lower := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).mp (bal k).1) hB.le
    nlinarith only [lower,(bal j).2]
  have pos := (div_pos ha hB).trans_le (bal (π 0)).1
  refine ⟨(le_div_iff₀ pos).mpr ?_,(div_le_iff₀ pos).mpr (bound _ _)⟩
  rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hB),mul_comm]
  exact bound _ _

/-- Balance bounds the centers at all embeddings. Normalizing the biform
coefficients first removes their size from the compactness bound. -/
theorem windowCellEquationBounds {K : Type} [Field K] [NumberField K] {h l s : ℕ} (T : IntegralEmbeddingChart K 5)
    (σ : gridCoefficientField K →+* ℂ) (I : Fin (h+1) ↪ Fin 5) (ξ B : ℝ) (hξ : 0 ≤ ξ) (hB : 0 < B)
    (W : Set (BiPoly (h+1) × ℝ × 𝓞 K)) (data : ∀ v ∈ W, bidegree v.1 l s ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
      ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) :
    ∀ v ∈ windowCellEquations T σ I ξ W, bidegree v.1 l s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ max 1 (B^2) ∧
      ∀ i, ‖v.2.2 i‖ ≤ max 1 (B^2) := by
  rintro _ ⟨⟨P,X,a⟩,mem,rfl⟩
  obtain ⟨deg,nz,one,A,ha,bal⟩ := data _ mem
  change bidegree (map _ P) l s ∧ map _ P ≠ 0 ∧ ‖((X^(-ξ):ℝ):ℂ)‖ ≤ _ ∧ _
  refine ⟨fun m hm => deg m (support_map_subset _ _ hm),?_,?_,?_⟩
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (gridComplexExtension σ).injective)).mpr nz
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans one) _)]
    exact (Real.rpow_le_one_of_one_le_of_nonpos one (neg_nonpos.mpr hξ)).trans (le_max_left ..)
  · intro i
    exact ((balancedConjugateRatioBounds T σ a B A hB ha bal (I i.succ)).2).trans (le_max_right ..)

private theorem composePairedAxes {R : Type*} {h : ℕ} (I : Fin h ↪ Fin 5) (x y : Fin 5 → R) :
    Sum.elim x y ∘ Sum.map I I = Sum.elim (x ∘ I) (y ∘ I) := by
  funext i; cases i <;> rfl

/-- Project a point of the original cone to the chosen equation, including
points on exceptional projection fibers. -/
theorem projectedSectionAtPoint {F : Type*} [Field F] [Algebra ℂ F] (Z : Branch F) {h l s : ℕ}
    (I : Fin h ↪ Fin 5) (P : BiPoly h) (sec : sectionEquation Z I P l s) (a b : Fin 5 → ℂ)
    (point : Sum.elim a b ∈ zeroLocus ℂ (imageIdeal Z (Function.Embedding.refl _))) :
    eval (Sum.elim (a ∘ I) (b ∘ I)) P = 0 := by
  have mem : P ∈ imageIdeal Z I := sec.2.2 ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton P))
  have lifted : rename (Sum.map I I) P ∈ imageIdeal Z (Function.Embedding.refl _) := by
    change (eval₂Hom _ _ (rename (Sum.map I I) P)) = 0
    rw [eval₂Hom_rename,composePairedAxes]
    exact mem
  simpa only [aeval_eq_eval,eval_rename,composePairedAxes] using point _ lifted

/-- For actual balanced cells. The window supplies geometric contact
on the normalized limits of its own conjugate equations. One
projected equation tested at the original points supplies every
analytic sample. The threshold in X is uniform over branches and cells. -/
theorem pairedWindowCellSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b k l s : ℕ) (hk : 0 < k)
    (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b) (ls : 0 < l+s)
    (hi lo ξ w D ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < D)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5)
    (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) (j : Fin (r+1)) (diff : 0 ≠ j)
    (W : Set (BiPoly (r+1) × ℝ × 𝓞 K)) (data : ∀ v ∈ W, bidegree v.1 l s ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
      ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) :
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    (∀ (σ : gridCoefficientField K →+* ℂ), ∀ z ∈ pairedRelationLimits
      (windowClearedEquation l s (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
      (realizedWindowParameters l s (windowCellEquations T σ I ξ W)),
      ∃ m, Finsupp.weight weights m ≤ D ∧ z m ≠ 0) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → Algebra.trdeg ℂ F = r → Algebra.trdeg ℂ (blockField Z.a) = r →
      k ≤ Module.finrank (pairedField Z I) F → ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ P : BiPoly (r+1), sectionEquation Z I P l s →
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D/(k:ℝ)^(1/(r:ℝ)) < ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (M μ n₀ : ℕ) (α₀ β₀ : 𝓞 K), X^w ≤ (M:ℝ) → X ≤ n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right → (P,X,α₀) ∈ W →
      ∀ (n : Fin N → ℕ) (α β : Fin N → 𝓞 K),
      (∀ i, X ≤ n i ∧ balancedIntegralInput T θ μ B (n i,α i,β i)) →
      (∀ i, integralGridAxis T (α i) = left ∧ integralGridAxis T (β i) = right) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) left) = directionGridCell M (integralGridDirection T α₀ left)) →
      (∀ i, Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i)) ∈
        zeroLocus ℂ (imageIdeal Z (Function.Embedding.refl _))) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      ∀ (c g : Fin N → ℤ), (∀ i z, c i*(pts i).1.val z = T.coord (α i) (Equiv.swap 0 left z)) →
      (∀ i z, g i*(pts i).2.val z = T.coord (β i) (Equiv.swap 0 right z)) →
      ∃ Q : BiPoly 5, bidegree Q (m*a+(k-1)) (m*b+(k-1)) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0 := by
  intro weights ref contact
  choose charts sample using fun σ => windowEquationSamples T σ B hB left right I j θ l s w ξ D (max 1 (B^2))
    (le_max_left ..) _ (windowCellEquationBounds T σ I ξ B hξ₀ hB W data)
    (fun eqn => diff ((I.injective ((gridConjugateRootsInjective T θ model σ) eqn)).symm)) (contact σ)
  let A := ∑ i, ‖T.σ i (θ:K)‖
  have size (σ : gridCoefficientField K →+* ℂ) : ‖σ (gridFieldEmbeddings T 0 (θ:K))‖ ≤ A := by
    obtain ⟨π,emb⟩ := gridFieldPermutation T σ
    rw [emb]
    exact single_le_sum (f := fun i => ‖T.σ i (θ:K)‖) (fun i _ => norm_nonneg _) (mem_univ (π 0))
  filter_upwards [pairedWindowSection.{u} T θ model r bound a b k hk hr ha hb hi lo ξ w D ρ H J hξ hw hD hH hJ
    left right I axis j diff ref charts] with m cut
  filter_upwards [cut,eventually_ge_atTop 1,eventually_gt_atTop (2*A)] with
    X cutX one large F _ _ Z roots dim leftDim degree d mixed segre P sec V t strict S prime prod N base pts same regular
    M μ n₀ α₀ β₀ mesh hx₀ bal₀ left₀ right₀ mem n α β inp axes cell points heights c g repA repB
  apply cutX F Z roots dim leftDim degree d mixed segre l s ls P sec strict S prime prod base pts same regular
    c g α β repA repB heights
  intro σ
  obtain ⟨π,_,_,_,outside,values⟩ := windowConjugateEquation T Z θ roots I P sec σ
  have big : 2*‖σ (gridFieldEmbeddings T 0 (θ:K))‖ < X := lt_of_le_of_lt (by linarith [size σ]) large
  apply sample σ X M μ one mesh n α β n₀ α₀ β₀ left₀ right₀ (big.trans_le hx₀) bal₀ axes
    (fun i => ⟨big.trans_le (inp i).1,inp i⟩) cell (map (gridComplexExtension σ).toRingHom P)
    ⟨(P,X,α₀),mem,rfl⟩ outside
  intro i
  rw [values,projectedSectionAtPoint Z I P sec _ _ (points i),map_zero]

end
end SquareFreeQuintic
