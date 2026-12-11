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

/-- One actual cut on a fixed branch and class. For any permissible list of
integral samples a section of the given bidegree contains all of them. -/
def pairedClassSampleSection {K : Type} {F : Type*} [Field K] [NumberField K] [Field F] [Algebra ℂ F]
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (Z : Branch F) (r a b m : ℕ)
    (hi lo w ρ H J B X : ℝ) (left right : Fin 5) : Prop :=
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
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
      ∃ Q : BiPoly 5, bidegree Q (m*a) (m*b) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0

/-- One prescribed degree and scale, uniform over all branches and samples of this image type. -/
def pairedImageDegreeCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (r bound a b l s : ℕ) (hi lo w ρ H J B : ℝ)
    (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (m : ℕ) (X : ℝ) : Prop :=
    ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → Algebra.trdeg ℂ F = r → Algebra.trdeg ℂ (blockField Z.a) = r →
      ∀ (d : ℕ → ℕ), MixedDegrees Z r d → mixedVolume r d 1 1 ≤ bound →
      ∀ P : BiPoly (r+1), sectionEquation Z I P l s →
      pairedClassSampleSection T θ Z r a b m hi lo w ρ H J B X left right

/-- Uniform cutting with one group of columns. Both projection types are
allowed. The section vanishes on all sampled integral pairs of the
selected good class and is nonzero on the original branch. -/
def pairedImageCellCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (θ : 𝓞 K) (r bound a b l s : ℕ) (hi lo w ρ H J B : ℝ)
    (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) : Prop :=
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      pairedImageDegreeCut.{u} T θ r bound a b l s hi lo w ρ H J B left right I m X

/-- In dimensions two and three, interpolation of the Laurent
boundary gives a cut for every (l,1) image at the threshold. -/
theorem rightLinearInterpolatedSection {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (r bound a b l d : ℕ)
    (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b) (fit : Interpolates (r+1) l 1 d)
    (hi lo ξ w ρ H J B : ℝ) (hξ₀ : 0 ≤ ξ) (hξ : ξ < 1) (hw : 0 < w)
    (hH : 0 < H) (hJ : 0 < J) (hB : 0 < B) (left right : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) :
    let V := pairedVolume r l 1
    let t := (b:ℝ)/a
    let D := max ((d:ℝ)*w) (1-ξ+((l-2:ℕ):ℝ)*w)
    jointThreshold r (V 1 t) ((hi+t*(5-2*lo))/5) ξ (filtrationMean V t) w D < ρ →
      pairedImageCellCut.{u} T θ r bound a b l 1 hi lo w ρ H J B left right I := by
  intro V t D strict
  let W : Set (BiPoly (r+1) × ℝ × 𝓞 K) := {v | bidegree v.1 l 1 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A}
  let family := {P : BiPoly (r+1) | bidegree P l 1}
  have order : windowFamilyBoundaryOrder (l := l) (s := 1) family d := fun P mem z c A _ lim =>
    movingWindowInterpolation fit P mem z c A lim
  have contact (σ : gridCoefficientField K →+* ℂ) := rightLinearWindowLimitOrderOfContact family order
    (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))) (max 1 (B^2)) w ξ (le_max_left ..) hw.le
    (windowCellEquations T σ I ξ W)
  have data σ : ∀ v ∈ windowCellEquations T σ I ξ W, (v.1 ∈ family ∧ bidegree v.1 l 1 ∧ v.1 ≠ 0) ∧
      ‖v.2.1‖ ≤ max 1 (B^2) ∧ ∀ i, 1/max 1 (B^2) ≤ ‖v.2.2 i‖ ∧ ‖v.2.2 i‖ ≤ max 1 (B^2) := by
    intro v hv
    obtain ⟨deg,nz,scale,upper⟩ := windowCellEquationBounds T σ I ξ B hξ₀ hB W (fun _ h => h) v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := h₀.2.2.2
    exact ⟨⟨deg,deg,nz⟩,scale,fun i => ⟨(one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I i.succ)).1),upper i⟩⟩
  have dp : 0 < D := lt_of_lt_of_le (add_pos_of_pos_of_nonneg (sub_pos.mpr hξ) (by positivity)) (le_max_right ..)
  let j : Fin (r+1) := ⟨1,by omega⟩
  have diff : 0 ≠ j := fun eq => by have := congrArg Fin.val eq; simp [j] at this
  unfold pairedImageCellCut
  filter_upwards [pairedWindowCellSection.{u} T θ model r bound a b 1 l 1 (by decide) hr ha hb (by omega)
    hi lo ξ w D ρ H J B hξ₀ hξ hw dp hH hJ hB left right I axis j diff
    W (fun _ h => h) (fun σ => contact σ (data σ))] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots dim dimA md mixed bounded P sec
    S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun h => sec.2.1 (h ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨sec.1,nz,one,A,ap,fun i => (bal i).1⟩
  let := pairedProjectionFinite Z r I dim dimA
  exact cutX F Z roots dim dimA Module.finrank_pos md mixed bounded P sec (by simpa using strict)
    S prime prod base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

end
end SquareFreeQuintic
