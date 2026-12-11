/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIncidence

/-! Incidence of a full parent class in the deletion tree. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- A cubic from the original incidence equations enters the actual parent
kernel. If the kernel does not cut the parent, its function field supplies
the branch, with the same two axes as the tree. -/
theorem gridChartIncidenceStep {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hF : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (pos : 0<μ)
    {ι : Type*} {d r : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ) (C : GridChartPiece)
    (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ) (l b : Fin 5) [C.1.IsPrime]
    (state : gridChartStateAt G i u (some C,V)) (room : 3≤G.degree i)
    (spanCols : ∀ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤G.degree i →
      ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=g)
    (stable : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,C.1=C.1.map (MvPolynomial.mapEquiv (Fin 8) σ.toRingEquiv).toRingHom)
    (rows : ∀ z∈G.box,∃ (n : ℕ) (α β : 𝓞 K) (s t : ℤ), α≠0 ∧ β≠0 ∧ α^2*β=(μ:𝓞 K)*((n:𝓞 K)-θ) ∧
      (∀ k,s*(G.dir z).1.val k=T.coord α (Equiv.swap 0 l k)) ∧
       ∀ k,t*(G.dir z).2.val k=T.coord β (Equiv.swap 0 b k)) :
    let plan := chartTreePlan G
    let W := patchBlockKernel plan u i (some C,V) blocks
    let next := patchResidueNext plan u i (some C,V) W
    (∃ child,next.1=some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1<affineDimension C.1) ∨
    let w := genericPoint C.1
    let A := fun k => aeval w (gridChartForms G.a (G.vars.symm ∘ Sum.inl) (integralGridMatrix T l) k)
    let B := fun k => aeval w (gridChartForms G.b (G.vars.symm ∘ Sum.inr) (integralGridMatrix T b) k)
    ∃ D : Branch (FractionRing (MvPolynomial (Fin 8) ℂ ⧸ C.1)), D.f=f ∧ D.θ=(fun k => T.σ k (θ:K)) ∧
      A 0≠0 ∧ B 0≠0 ∧ (∀ k,A k=A 0*D.a k) ∧ ∀ k,B k=B 0*D.b k := by
  obtain ⟨C',same,_,dim,deg,_,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  let Z := {z : G.box // onGridPatch G.vars G.a G.b C.1 C.2 (G.dir z) ∧
    pairedResidueClass (cumulativeBlockPrimes blocks i) (G.dir u) (G.dir z)}
  let center : Z := ⟨u,hit,fun _ _ _ => rfl⟩
  rcases gridParentIncidenceOrCut T f hF θ model μ pos C.1 stable G.vars G.a G.b l b center
      (fun z : Z => G.dir z.val) (fun z => G.axes z.val z.val.property) (fun z => z.property.1.1)
      (fun z => rows _ z.val.property) with ⟨g,small,proper,zero⟩ | branch
  · left
    obtain ⟨v,eqn⟩ := spanCols g (small.trans room)
    apply (gridChartDropOfSection G u i C V blocks inferInstance dim deg hit g proper v
      (by rw [eqn,sub_self]; exact C.1.zero_mem) ?_).2
    exact fun z hz patch cls => zero ⟨⟨z,hz⟩,patch,cls⟩
  · exact Or.inr branch

end
end SquareFreeQuintic
