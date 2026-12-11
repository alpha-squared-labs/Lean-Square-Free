/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.QuadraticWindowBudget
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- The nonbirational (2,1) rows. The chosen ratio field is proper,
hence has degree at least two. The extra group of independent
columns raises each degree of the cutting section by one. -/
theorem threefoldQuadraticCoverCutAt {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo w ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let t := (b:ℝ)/a
    let h := (hi+t*(5-2*lo))/5
    ((t=1/2 ∧ w=0.15605 ∧ 0.0652≤ρ ∧ h≤1/2+1/50000) ∨
      (t=3/2 ∧ w=19/125 ∧ ρ=0.063975 ∧ h≤(1.4851+(3/2)*2.0302)/5)) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, sectionEquation Z I P 2 1 → pairedField Z I ≠ ⊤ →
      pairedClassSampleSection T θ Z 3 (m*a+1) (m*b+1) 1 hi lo w ρ H J B X left right := by
  intro t h row
  let ξ := 1-5*w
  have wp : 0 < w := by rcases row with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> norm_num
  have ξp : 0 ≤ ξ := by rcases row with ⟨_,rfl,_,_⟩ | ⟨_,rfl,_,_⟩ <;> norm_num [ξ]
  have ξ₁ : ξ < 1 := by dsimp [ξ]; linarith
  let W : Set (BiPoly 4 × ℝ × 𝓞 K) := {v | bidegree v.1 2 1 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A}
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation 2 1 (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters 2 1 (windowCellEquations T σ I ξ W)),
        ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ 5*w ∧ v m ≠ 0 := by
    have sharp := quadraticWindowInterpolationOrder (fun i => σ (gridFieldEmbeddings T (I i) (θ:K)))
      (max 1 (B^2)) w ξ (le_max_left ..) wp.le (windowCellEquations T σ I ξ W)
    simp only [ξ,sub_sub_cancel,max_self] at sharp ⊢
    apply sharp
    intro v hv
    obtain ⟨deg,nz,sc,upper⟩ := windowCellEquationBounds T σ I ξ B ξp hB W (fun _ h => h) v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := h₀.2.2.2
    refine ⟨deg,nz,sc,fun j => ⟨?_,upper j⟩⟩
    exact (one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
      (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I j.succ)).1)
  have strict : jointThreshold 3 (pairedVolume 3 2 1 1 t) h ξ (filtrationMean (pairedVolume 3 2 1) t) w (5*w)/
      (2:ℝ)^(1/(3:ℝ)) < ρ := by
    rcases row with ⟨val,rfl,budget,cost⟩ | ⟨val,rfl,rfl,cost⟩
    · rw [val]; exact (threefoldQuadraticHalfWindowBudgets h cost).2.trans_le budget
    · rw [val]; exact (threefoldQuadraticCoverBudgets h).2 cost
  filter_upwards [pairedWindowCellSection.{u} T θ model 3 bound a b 2 2 1 (by decide) (Or.inr rfl) ha hb (by decide)
    hi lo ξ w (5*w) ρ H J B ξp ξ₁ wp (by positivity) hH hJ hB left right I axis j diff W (fun _ h => h) contact] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots full d mixed bounded P sec proper
  intro S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun hz => sec.2.1 (hz ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨sec.1,nz,one,A,ap,fun i => (bal i).1⟩
  let := pairedProjectionFinite Z 3 I full.1 full.2.1
  have positive : 0 < Module.finrank (pairedField Z I) F := Module.finrank_pos
  have ne := mt IntermediateField.finrank_eq_one_iff_eq_top.mp proper
  have rank : 2 ≤ Module.finrank (pairedField Z I) F := by omega
  simpa only [Nat.one_mul,show (2:ℕ)-1=1 by decide] using
    cutX F Z roots full.1 full.2.1 rank d mixed bounded P sec strict S prime prod base pts same regular
      M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

/-- The nonbirational cut at the original thresholds. -/
theorem threefoldQuadraticCoverCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hi lo w ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let t := (b:ℝ)/a
    let h := (hi+t*(5-2*lo))/5
    ((t=1/2 ∧ w=0.15605 ∧ ρ=0.06825 ∧ h≤1/2+1/50000) ∨
      (t=3/2 ∧ w=19/125 ∧ ρ=0.063975 ∧ h≤(1.4851+(3/2)*2.0302)/5)) →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, sectionEquation Z I P 2 1 → pairedField Z I ≠ ⊤ →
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
      ∃ Q : BiPoly 5, bidegree Q (m*a+1) (m*b+1) ∧ Q ∉ imageIdeal Z (Function.Embedding.refl _) ∧
        ∀ i, eval (Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))) Q = 0 := by
  intro ref t h row
  have selected : (t=1/2 ∧ w=0.15605 ∧ 0.0652≤ρ ∧ h≤1/2+1/50000) ∨
      (t=3/2 ∧ w=19/125 ∧ ρ=0.063975 ∧ h≤(1.4851+(3/2)*2.0302)/5) := by
    rcases row with ⟨half,mesh,rfl,cost⟩ | central
    · exact Or.inl ⟨half,mesh,by norm_num,cost⟩
    · exact Or.inr central
  simpa only [pairedClassSampleSection,Nat.one_mul] using
    threefoldQuadraticCoverCutAt.{u} T θ model bound a b ha hb hi lo w ρ H J B hH hJ hB left right I axis j diff selected

end
end SquareFreeQuintic
