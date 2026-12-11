/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Windows.Threefolds.QuarticWindowBudget

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- Both (4,1) projection types cut at half slope with their
original coordinate heights. The birational case uses order
seven, and the degree-two case uses order eight by interpolation. -/
theorem threefoldQuarticWindowCut {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ) (bound a b k : ℕ) (hk : k=1 ∨ k=2) (ha : 0 < a) (hb : 0 < b)
    (hi lo ρ H J B : ℝ) (hH : 0 < H) (hJ : 0 < J)
    (hB : 0 < B) (left right : Fin 5) (I : Fin 4 ↪ Fin 5) (axis : I 0 = 0) (j : Fin 4) (diff : 0 ≠ j) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let t := (b:ℝ)/a
    let h := (hi+t*(5-2*lo))/5
    t=1/2 → h ≤ 1/2+1/50000 → 0.0652 ≤ ρ →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F),
      (∀ i, Z.θ i = T.σ i (θ:K)) → fullProjections Z 3 →
      ∀ (d : ℕ → ℕ), MixedDegrees Z 3 d → mixedVolume 3 d 1 1 ≤ bound →
      ∀ P : BiPoly 4, sectionEquation Z I P 4 1 → (k=1 ↔ pairedField Z I = ⊤) →
      ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime), X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ {N : ℕ} (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin N → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := 3) (k := 5) p base pts) →
      ∀ (M μ n₀ : ℕ) (α₀ β₀ : 𝓞 K), X^(0.15605:ℝ) ≤ (M:ℝ) → X ≤ n₀ → balancedIntegralInput T θ μ B (n₀,α₀,β₀) →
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
  intro ref t h half cost budget
  let w : ℝ := 0.15605
  let ξ := 1-((k:ℝ)+4)*w
  let d := k+6
  let θ₀ := fun i => T.σ i (θ:K)
  let family (J : Fin 4 ↪ Fin 5) : Set (BiPoly 4) :=
    {P | bidegree P 4 1 ∧ (k=1 → rightLinearWindowRealized.{u} 3 4 θ₀ J P)}
  let W : Set (BiPoly 4 × ℝ × 𝓞 K) := {v | (bidegree v.1 4 1 ∧ v.1 ≠ 0 ∧ 1 ≤ v.2.1 ∧
    ∃ A : ℝ, 0 < A ∧ ∀ i, comparable B ‖T.σ i (v.2.2:K)‖ A) ∧ v.1 ∈ family I}
  have data (v) (mem : v ∈ W) := mem.1
  have kp : 0 < k := by omega
  have ξ₀ : 0 ≤ ξ := by rcases hk with rfl | rfl <;> norm_num [ξ,w]
  have ξ₁ : ξ < 1 := by rcases hk with rfl | rfl <;> norm_num [ξ,w]
  have order (J : Fin 4 ↪ Fin 5) : windowFamilyBoundaryOrder (l := 4) (s := 1) (family J) d := by
    intro P mem z c A bounds lim
    rcases hk with rfl | rfl
    · choose F fld alg D same full sec using fun n => (mem n).2 rfl
      exact @quarticBoundaryContact F fld alg D J P z c A (fun n => ⟨(same n).trans (same 0).symm,full n,sec n⟩) bounds lim
    · have interp : Interpolates 4 4 1 8 := interpolationTable (4,1,8) (by decide)
      exact movingWindowInterpolation interp P (fun n => (mem n).1) z c A lim
  have contact (σ : gridCoefficientField K →+* ℂ) :
      ∀ v ∈ pairedRelationLimits (windowClearedEquation 4 1 (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))))
        (realizedWindowParameters 4 1 (windowCellEquations T σ I ξ W)),
        ∃ m, Finsupp.weight (Option.elim' (1-ξ) (fun _ : Fin 3 => w)) m ≤ (d:ℝ)*w ∧ v m ≠ 0 := by
    obtain ⟨J₀,transport⟩ := conjugateRightLinearWindowRealized.{u} (l := 4) T θ I σ
    have sharp := rightLinearWindowLimitOrderOfContact (family J₀) (order J₀)
      (fun i => σ (gridFieldEmbeddings T (I i) (θ:K))) (max 1 (B^2)) w ξ (le_max_left ..) (by norm_num [w])
      (windowCellEquations T σ I ξ W)
    have eqD : max ((d:ℝ)*w) (1-ξ+((4-2:ℕ):ℝ)*w) = d*w := by
      apply max_eq_left
      simp [d,ξ]; ring_nf; rfl
    rw [eqD] at sharp
    apply sharp
    intro v hv
    obtain ⟨deg,nz,sc,upper⟩ := windowCellEquationBounds T σ I ξ B ξ₀ hB W data v hv
    obtain ⟨v₀,h₀,rfl⟩ := hv
    obtain ⟨A,ap,bal⟩ := (data v₀ h₀).2.2.2
    exact ⟨⟨⟨deg,fun h => transport _ (h₀.2.2 h)⟩,deg,nz⟩,sc,fun j => ⟨
      (one_div_le_one_div_of_le (sq_pos_of_pos hB) (le_max_right 1 (B^2))).trans
        (by simpa only [one_div] using (balancedConjugateRatioBounds T σ v₀.2.2 B A hB ap bal (I j.succ)).1),upper j⟩⟩
  have strict : jointThreshold 3 (pairedVolume 3 4 1 1 t) h ξ (filtrationMean (pairedVolume 3 4 1) t) w (d*w)/
      (k:ℝ)^(1/(3:ℝ)) < ρ := by
    rw [half]
    apply lt_of_lt_of_le _ budget
    simpa only [d,Nat.cast_add,Nat.cast_ofNat,ξ,w] using threefoldQuarticWindowBudgets k hk h cost
  filter_upwards [pairedWindowCellSection.{u} T θ model 3 bound a b k 4 1 kp (Or.inr rfl) ha hb (by decide)
    hi lo ξ w (d*w) ρ H J B ξ₀ ξ₁ (by norm_num [w]) (by dsimp [d,w]; positivity) hH hJ hB left right I axis j diff W data contact] with m cut
  filter_upwards [cut,eventually_ge_atTop 1] with X cutX one F _ _ Z roots full md mixed bounded P sec branch
    S prime prod N base pts same regular M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx
  obtain ⟨A,J₀,ap,_,bal⟩ := bal₀.2
  have nz : P ≠ 0 := fun hz => sec.2.1 (hz ▸ Ideal.zero_mem _)
  have mem : (P,X,α₀) ∈ W := ⟨⟨sec.1,nz,one,A,ap,fun i => (bal i).1⟩,sec.1,fun h =>
    ⟨F,inferInstance,inferInstance,Z,funext roots,full,sec,branch.mp h⟩⟩
  let := pairedProjectionFinite Z 3 I full.1 full.2.1
  have positive : 0 < Module.finrank (pairedField Z I) F := Module.finrank_pos
  have rank : k ≤ Module.finrank (pairedField Z I) F := by
    rcases hk with rfl | rfl
    · exact positive
    · have proper := mt branch.mpr (by decide : ¬(2:ℕ)=1)
      have ne := mt IntermediateField.finrank_eq_one_iff_eq_top.mp proper
      omega
  exact cutX F Z roots full.1 full.2.1 rank md mixed bounded P sec strict S prime prod base pts same regular
    M μ n₀ α₀ β₀ mesh hx₀ bal₀ ax bx mem

end
end SquareFreeQuintic
