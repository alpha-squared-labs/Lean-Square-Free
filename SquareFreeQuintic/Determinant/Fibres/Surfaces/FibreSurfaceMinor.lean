/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartSampleSection
public import SquareFreeQuintic.Counting.Windows.Sections.WindowSectionCut

/-! The comparison on the actual integral minors of a cumulative class. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Independent columns of one bidegree cut the actual parent once their normalized determinants at all embeddings fit the same
strict norm budget. Each minor uses the original representatives and all
good primes of the selected subproduct. -/
theorem gridChartFibreDropOfMinorBounds {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    {A B ℓ k : ℕ} (hk : 0 < k) (length : 0 < ℓ) (H J C δ : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type} {d r μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
      {G : GridChartTree ι d} (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      0 < balance →
      ∀ (u : G.box) (i : ℕ) (parent : GridChartPiece) [parent.1.IsPrime]
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      gridChartStateAt G i u (some parent,V) → affineDimension parent.1 = k →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v, Fintype.linearCombination ℂ (G.columns i parent) v = P) →
      A+B ≤ G.degree i →
      ∀ (bad : ℤ), gridChartGoodAway G u (some parent,V) bad →
      ∀ (S : Finset ℕ), S ⊆ cumulativeBlockPrimes blocks i →
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, ¬(p:ℤ) ∣ bad) →
      ∀ (ρ saving : ℝ), X^ρ ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      (ℓ:ℝ)*((A:ℝ)*(η/5)+(B:ℝ)*((5-2*η)/5))-saving+δ ≤ ρ*monomialWeight k ℓ →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ parent.1))),
      (∀ j, D.θ j = T.σ j (θ:K)) → GridChartBranchCoordinates T G parent l b D →
      ∀ (rows : Fin ℓ → FilteredSectionIndex 5 A B), (∀ j, rows j ∈ filteredSectionMenu 5 A B) →
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
        ((pairedBoundarySection D.θ 0 1)^(rows j).1.val*filteredSectionMonomial (rows j))) →
      (∀ pick : Fin ℓ → GridChartClass G u i parent blocks, ∀ σ : gridCoefficientField K →+* ℂ,
        ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows
          (fun _ => Fin.elim0) (fun _ => Fin.elim0)
          (fun k => (box.sample (pick k).val).2.1) (fun k => (box.sample (pick k).val).2.2)).det‖ ≤
          C*X^(-saving)) →
      gridChartStrictChild G u i parent V blocks := by
  classical
  filter_upwards [quinticWindowMinorVanishes (h := 5) (A := A) (B := B) (n := 0) (ℓ := ℓ)
    (d := 8-k) (r := k) T θ model hk H J C δ hH hJ hC hδ] with X vanish
  intro ι d r μ M η balance l b G box hb u i parent primeParent V blocks state dim spanCols room
    bad good S subset primes cop ρ saving product margin D roots coords rows menu independent estimate
  let Z := GridChartClass G u i parent blocks
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  let α (z : Z) := (box.sample z.val).2.1
  let β (z : Z) := (box.sample z.val).2.2
  let c (z : Z) := (box.content z.val).1
  let g (z : Z) := (box.content z.val).2
  let pts (z : Z) := G.dir z.val
  let I := Function.Embedding.refl (Fin 5)
  let empty : Fin ℓ → Fin 0 → Fin 5 := fun _ => Fin.elim0
  have live (z : Z) := gridChartBalancedIncidence box hb z.val
  have heights (z : Z) (τ : K →ₐ[ℚ] ℂ) :
      0 < ‖τ (α z:K)‖ ∧ 0 < ‖τ (β z:K)‖ ∧
        ‖τ (α z:K)‖ ≤ H*X^(η/5) ∧ ‖τ (β z:K)‖ ≤ J*X^((5-2*η)/5) := by
    have h := box.height z.val (T.σ.symm τ.toRingHom)
    rw [T.σ.apply_symm_apply] at h
    exact ⟨norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (live z).1)),
      norm_pos_iff.mpr ((map_ne_zero τ).mpr (by exact_mod_cast (live z).2.1)), h⟩
  have root (j : Fin 5) : D.θ j = ref (gridFieldEmbeddings T j (θ:K)) := roots j
  have ind : LinearIndependent ℂ (fun j => aeval (Sum.elim (D.a ∘ I) (D.b ∘ I))
      ((pairedBoundarySection (D.θ ∘ I) 0 1)^(rows j).1.val*filteredSectionMonomial (rows j)) *
      ((∏ z, D.a (empty j z))*(∏ z, D.b (empty j z)))) := by
    simpa only [I,Function.Embedding.refl_apply,Function.comp_def,Fintype.prod_empty,mul_one] using independent
  obtain ⟨Q,degree,proper,zeros⟩ := integralWindowSectionCut T θ model ref D root length l b I 0 1 (by decide)
    rows menu empty empty pts c g α β (fun z => (live z).1) (fun z => (live z).2.1)
    (fun z => box.leftRep z.val) (fun z => box.rightRep z.val) ind (by
      intro pick
      obtain ⟨same,regular⟩ := gridChartClassGoodResidues G u i parent V blocks state dim pick bad good S subset primes cop
      exact vanish S primes η η saving ρ product (by simpa only [Nat.add_zero] using margin)
        (G.dir u) (pts ∘ pick) same regular l b I 0 1 (by decide) rows menu empty empty
        (c ∘ pick) (g ∘ pick) (α ∘ pick) (β ∘ pick) (fun j => box.leftRep (pick j).val)
        (fun j => box.rightRep (pick j).val) (fun j => heights (pick j)) (estimate pick))
  exact gridChartCumulativeSectionDrop box hb u i parent V blocks state spanCols D coords Q
    (by simpa only [Nat.add_zero] using degree) (by simpa only [Nat.add_zero] using room) proper zeros


/-- The norm comparison for a three-dimensional parent above a surface. -/
theorem gridChartFibreSurfaceDropOfMinorBounds {K : Type} [Field K] [NumberField K]
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    {A B ℓ : ℕ} (length : 0 < ℓ) (H J C δ : ℝ)
    (hH : 0 < H) (hJ : 0 < J) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type} {d r μ M : ℕ} {η balance : ℝ} {l b : Fin 5}
      {G : GridChartTree ι d} (box : GridChartBalancedBox T G θ μ M X η H J balance l b),
      0 < balance →
      ∀ (u : G.box) (i : ℕ) (parent : GridChartPiece) [parent.1.IsPrime]
      (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ),
      gridChartStateAt G i u (some parent,V) → affineDimension parent.1 = 3 →
      (∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ G.degree i →
        ∃ v, Fintype.linearCombination ℂ (G.columns i parent) v = P) →
      A+B ≤ G.degree i →
      ∀ (bad : ℤ), gridChartGoodAway G u (some parent,V) bad →
      ∀ (S : Finset ℕ), S ⊆ cumulativeBlockPrimes blocks i →
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, ¬(p:ℤ) ∣ bad) →
      ∀ (ρ saving : ℝ), X^ρ ≤ ((∏ p ∈ S,p:ℕ):ℝ) →
      (ℓ:ℝ)*((A:ℝ)*(η/5)+(B:ℝ)*((5-2*η)/5))-saving+δ ≤ ρ*monomialWeight 3 ℓ →
      ∀ (D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ parent.1))),
      (∀ j, D.θ j = T.σ j (θ:K)) → GridChartBranchCoordinates T G parent l b D →
      ∀ (rows : Fin ℓ → FilteredSectionIndex 5 A B), (∀ j, rows j ∈ filteredSectionMenu 5 A B) →
      LinearIndependent ℂ (fun j => aeval (Sum.elim D.a D.b)
        ((pairedBoundarySection D.θ 0 1)^(rows j).1.val*filteredSectionMonomial (rows j))) →
      (∀ pick : Fin ℓ → GridChartClass G u i parent blocks, ∀ σ : gridCoefficientField K →+* ℂ,
        ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows
          (fun _ => Fin.elim0) (fun _ => Fin.elim0)
          (fun k => (box.sample (pick k).val).2.1) (fun k => (box.sample (pick k).val).2.2)).det‖ ≤
          C*X^(-saving)) →
      gridChartStrictChild G u i parent V blocks := gridChartFibreDropOfMinorBounds T θ model (k := 3) (by decide) length H J C δ hH hJ hC hδ

end
end SquareFreeQuintic
