/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Sections.LeftLinearSurfaceBudget

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- The ten left-linear rows. A proper paired ratio field
in the (1,1) rows supplies the second group of columns. -/
theorem leftLinearTableCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b s k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) (j : Fin (r+1)) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let t := (b:ℝ)/a
    let h := (hi+t*(5-2*lo))/5
    ((r=3 ∧ ξ=0 ∧ leftLinearThreefoldRow s k t w ρ h) ∨ (r=2 ∧ leftLinearSurfaceRow s k t ξ w ρ h)) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z r →
      ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ P : BiPoly (r+1), sectionEquation Z I P 1 s → (s = 1 → pairedField Z I ≠ ⊤) →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := 8-r) p base pts) →
      ∀ (M μ n₀ : ℕ) (α₀ β₀ : 𝓞 K), X^w ≤ (M:ℝ) → X ≤ n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right →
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
  intro ref t h row
  have params : (r=2 ∨ r=3) ∧ 0 ≤ ξ ∧ ξ < 1 ∧ 0 < w ∧ ((s=1 ∧ k=2) ∨ k=1) := by
    rcases row with ⟨rfl,rfl,rows⟩ | ⟨rfl,rows⟩
    · rcases rows with ⟨_,rfl,_,_,hs⟩ | ⟨_,rfl,_,_,hs⟩ <;>
        exact ⟨Or.inr rfl,le_rfl,zero_lt_one,by norm_num,hs.imp id (fun h => h.2.2)⟩
    · rcases rows with ⟨rfl,_,_,hs⟩
      rcases hs with ⟨rfl,rfl,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩ <;> norm_num
  obtain ⟨dim,ξ₀,ξ₁,wp,groups⟩ := params
  have hk : 0 < k := by rcases groups with ⟨_,rfl⟩ | rfl <;> decide
  have strict : jointThreshold r (pairedVolume r 1 s 1 t) h ξ (filtrationMean (pairedVolume r 1 s) t) w
      ((2*(s:ℝ)+1)*w)/(k:ℝ)^(1/(r:ℝ)) < ρ := by
    rcases row with ⟨rfl,rfl,rows⟩ | ⟨rfl,rows⟩
    · exact leftLinearThreefoldBudgets _ rows
    · exact leftLinearSurfaceBudgets rows
  filter_upwards [leftLinearWindowSection.{u} T θ model r bound a b k s hk dim ha hb hi lo ξ w ρ H J B
    ξ₀ ξ₁ wp hH hJ hB left right I axis j diff] with m cut
  filter_upwards [cut] with X cutX F _ _ Z roots full d mixed bounded P sec proper
  let := pairedProjectionFinite Z r I full.1 full.2.1
  have positive : 0 < Module.finrank (pairedField Z I) F := Module.finrank_pos
  have deg : k ≤ Module.finrank (pairedField Z I) F := by
    rcases groups with ⟨hs,rfl⟩ | rfl
    · have ne := mt IntermediateField.finrank_eq_one_iff_eq_top.mp (proper hs)
      omega
    · exact positive
  exact cutX F Z roots full.1 full.2.1 deg d mixed bounded P sec strict

end
end SquareFreeQuintic
