/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowDiagonalLimits

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- The (1,1) threefold row of the cutting inequality. The birational paired
projection and the actual balanced integral center imply contact with D = w
at every embedding and every normalized limit before choosing the branch. -/
theorem threefoldBilinearWindowSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 1 1 →
      let V := pairedVolume 3 1 1
      let t := (b:ℝ)/a
      jointThreshold 3 (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w w < ρ →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 3) (k := 5) p base pts) →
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
      ∃ Q : BiPoly 5, bidegree Q (m*a) (m*b) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0 := by
  intro ref
  let W : Set (BiPoly 4 × ℝ × 𝓞 K) := {v | (bidegree v.1 1 1 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) ∧ diagonalWindowSupport v.1}
  have data (v) (hv : v ∈ W) := hv.1
  have contact (σ : gridCoefficientField K →+* ℂ) := diagonalWindowLimitOrder
    (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))) w ξ (max 1 (B^2)) ((B^2)⁻¹) hw.le
    (le_max_left ..) (inv_pos.mpr (sq_pos_of_pos hB)) (windowCellEquations T σ I ξ W)
  have realized (σ : gridCoefficientField K →+* ℂ) : ∀ v ∈ windowCellEquations T σ I ξ W,
      bidegree v.1 1 1 ∧ v.1 ≠ 0 ∧ diagonalWindowSupport v.1 ∧ ‖v.2.1‖ ≤ max 1 (B^2) ∧
      ∀ i, (B^2)⁻¹ ≤ ‖v.2.2 i‖ ∧ ‖v.2.2 i‖ ≤ max 1 (B^2) := by
    intro v hv
    obtain ⟨deg,nz,scale,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W data v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := (data v₀ h₀).2.2.2
    exact ⟨deg,nz,fun m hm => h₀.2 m (support_map_subset _ _ hm),scale,
      fun i => ⟨(balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I i.succ)).1,upper i⟩⟩
  filter_upwards [pairedWindowCellSection.{u} T θ model 3 bound a b 1 1 1 (by decide) (Or.inr rfl) ha hb (by decide)
    hi lo ξ w w ρ H J B hξ₀ hξ hw hw hH hJ hB left right I axis j diff W data
    (fun σ => contact σ (realized σ))] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots full d mixed bounded P sec
    V t strict S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨c,eqn⟩ := bilinearThreefold Z full I P sec
  have dia : diagonalWindowSupport P := eqn ▸ diagonalWindowSupportOfSum c
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := by intro hz; exact sec.1.2.1 (hz ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨⟨sec.1.1,nz,one,
    A,ap,fun i => (bal i).1⟩,dia⟩
  let := pairedProjectionFinite Z 3 I full.1 full.2.1
  simpa only [Nat.sub_self,Nat.add_zero] using cutX F Z roots full.1 full.2.1 Module.finrank_pos d mixed bounded
    P sec.1 (by simpa using strict) S prime prod base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

end
end SquareFreeQuintic
