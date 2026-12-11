/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.LeftLinearWindowLimits

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- Uniform cutting for a paired image of bidegree (1,s) in dimensions
two and three. Every embedding uses the spatial bound (2s+1)w,
while the ratio field degree divides the whole threshold. -/
theorem leftLinearWindowSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b k s : ℕ) (hk : 0 < k)
    (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5)
    (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) (j : Fin (r+1)) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → Algebra.trdeg ℂ F = r → Algebra.trdeg ℂ (blockField Z.a) = r →
      k ≤ Module.finrank (pairedField Z I) F → ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ P : BiPoly (r+1), sectionEquation Z I P 1 s →
      let V := pairedVolume r 1 s
      let t := (b:ℝ)/a
      jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w ((2*(s:ℝ)+1)*w)/(k:ℝ)^(1/(r:ℝ)) < ρ →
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
  intro ref
  let W : Set (BiPoly (r+1) × ℝ × 𝓞 K) := {v | bidegree v.1 1 s ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A}
  have contact (σ : gridCoefficientField K →+* ℂ) := leftLinearWindowLimitOrder s
    (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))) w ξ (max 1 (B^2)) ((B^2)⁻¹) hw.le (le_max_left ..)
    (inv_pos.mpr (sq_pos_of_pos hB)) (windowCellEquations T σ I ξ W)
  have realized (σ : gridCoefficientField K →+* ℂ) : ∀ v ∈ windowCellEquations T σ I ξ W,
      bidegree v.1 1 s ∧ v.1 ≠ 0 ∧ ‖v.2.1‖ ≤ max 1 (B^2) ∧
      ∀ i, (B^2)⁻¹ ≤ ‖v.2.2 i‖ ∧ ‖v.2.2 i‖ ≤ max 1 (B^2) := by
    intro v hv
    obtain ⟨deg,nz,sc,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W (fun _ h => h) v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := h₀.2.2.2
    exact ⟨deg,nz,sc,fun i => ⟨(balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I i.succ)).1,upper i⟩⟩
  filter_upwards [pairedWindowCellSection.{u} T θ model r bound a b k 1 s hk hr ha hb (by omega)
    hi lo ξ w ((2*(s:ℝ)+1)*w) ρ H J B hξ₀ hξ hw (by positivity) hH hJ hB left right I axis j diff
    W (fun _ h => h) (fun σ => contact σ (realized σ))] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots dim dimA rank d mixed bounded P sec
    V t strict S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun h => sec.2.1 (h ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨sec.1,nz,one,A,ap,fun i => (bal i).1⟩
  exact cutX F Z roots dim dimA rank d mixed bounded P sec strict S prime prod base pts same regular
    M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

end
end SquareFreeQuintic
