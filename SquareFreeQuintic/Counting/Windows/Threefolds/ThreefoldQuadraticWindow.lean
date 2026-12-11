/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowLimits

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- On a threefold with a birational (2,1) projection. All conjugate
equations and all coefficient limits satisfy the sharp bound max
(4w) (1-ξ) before fixing the branch and its integer samples. -/
theorem threefoldQuadraticWindowSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, birationalSection Z I P 2 1 →
      let V := pairedVolume 3 2 1
      let t := (b:ℝ)/a
      jointThreshold 3 (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w (max (4*w) (1-ξ)) < ρ →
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
  let θ₀ := fun i => T.σ i (θ:K)
  let W : Set (BiPoly 4 × ℝ × 𝓞 K) := {v | (bidegree v.1 2 1 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) ∧ quadraticWindowRealized.{u} θ₀ I v.1}
  have data (v) (hv : v ∈ W) := hv.1
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation 2 1 (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters 2 1 (windowCellEquations T σ I ξ W)),
        ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ max (4*w) (1-ξ) ∧ v m ≠ 0 := by
    obtain ⟨J₀,transport⟩ := conjugateQuadraticWindowRealized.{u} T θ I σ
    apply quadraticWindowLimitOrder.{u} θ₀ J₀ _ (max 1 (B^2)) _ _ (le_max_left ..) hw.le
    intro v hv
    obtain ⟨_,_,scale,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W data v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := (data v₀ h₀).2.2.2
    refine ⟨transport _ h₀.2,scale,fun i => ⟨?_,upper i⟩⟩
    exact (one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I i.succ)).1)
  have dp : 0 < max (4*w) (1-ξ) := (sub_pos.mpr hξ).trans_le (le_max_right ..)
  filter_upwards [pairedWindowCellSection.{u} T θ model 3 bound a b 1 2 1 (by decide) (Or.inr rfl) ha hb (by decide)
    hi lo ξ w (max (4*w) (1-ξ)) ρ H J B hξ₀ hξ hw dp hH hJ hB left right I axis j diff W data contact] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots full d mixed bounded P sec
    V t strict S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun hz => sec.1.2.1 (hz ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨⟨sec.1.1,nz,one,A,ap,fun i => (bal i).1⟩,
    F,inferInstance,inferInstance,Z,funext roots,full,sec⟩
  let := pairedProjectionFinite Z 3 I full.1 full.2.1
  simpa only [Nat.sub_self,Nat.add_zero] using cutX F Z roots full.1 full.2.1 Module.finrank_pos d mixed bounded
    P sec.1 (by simpa using strict) S prime prod base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

end
end SquareFreeQuintic
