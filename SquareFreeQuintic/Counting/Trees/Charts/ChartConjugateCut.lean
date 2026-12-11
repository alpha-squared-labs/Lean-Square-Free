/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartIncidenceTree
public import SquareFreeQuintic.Geometry.Charts.ChartEquationDegree

/-! Conjugate components and the rational samples. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Coefficient automorphisms commute with evaluation at the rational
affine ratios of the two primitive blocks. -/
theorem gridChartEvalConjugate (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5)
    (p : PrimitiveGridBlock × PrimitiveGridBlock) (σ : ℂ ≃ₐ[ℚ] ℂ) (g : MvPolynomial (Fin 8) ℂ) :
    eval (gridAffineRatios vars a b p) (mapEquiv (Fin 8) σ.toRingEquiv g)=
      σ (eval (gridAffineRatios vars a b p) g) := by
  let z := gridAffineRatios (F := ℂ) vars a b p
  have fixed : σ.toRingHom ∘ z=z := by
    funext k
    dsimp [z,gridAffineRatios]
    cases vars k <;> simp
  have h := map_eval σ.toRingHom z g
  rw [fixed] at h
  exact h.symm

/-- For each fixed parent there is a finite degree at which its equations
define it set-theoretically. The bound here can depend on the parent. -/
theorem gridParentEquationDegree (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] :
    ∃ e : ℕ,(Ideal.span {g : MvPolynomial (Fin 8) ℂ | g∈I ∧ g.totalDegree≤e}).radical=I := by
  classical
  obtain ⟨s,hs⟩ := I.fg_of_isNoetherianRing
  let e := s.sup MvPolynomial.totalDegree
  have equal : Ideal.span {g : MvPolynomial (Fin 8) ℂ | g∈I ∧ g.totalDegree≤e}=I := by
    apply le_antisymm
    · exact Ideal.span_le.mpr fun g (h : g∈I ∧ _) => h.1
    · conv_lhs => rw [←hs]
      apply Ideal.span_le.mpr
      intro g hg
      exact Ideal.subset_span ⟨hs ▸ Ideal.subset_span hg,Finset.le_sup hg⟩
  exact ⟨e,(congrArg Ideal.radical equal).trans (Ideal.IsPrime.radical inferInstance)⟩

/-- A non-stable parent with set-theoretic equations through degree e
admits a proper cut of degree at most e through all its rational rows. -/
theorem gridParentConjugateCut (I : Ideal (MvPolynomial (Fin 8) ℂ)) [I.IsPrime] (e : ℕ)
    (defined : (Ideal.span {g : MvPolynomial (Fin 8) ℂ | g∈I ∧ g.totalDegree≤e}).radical=I)
    (moves : ¬∀ σ : ℂ ≃ₐ[ℚ] ℂ,I=I.map (mapEquiv (Fin 8) σ.toRingEquiv).toRingHom)
    (vars : Fin 8 ≃ (Fin 4 ⊕ Fin 4)) (a b : Fin 5) :
    ∃ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤e ∧ g∉I ∧
      ∀ p : PrimitiveGridBlock × PrimitiveGridBlock,
      (∀ q∈I,eval (gridAffineRatios vars a b p) q=0) → eval (gridAffineRatios vars a b p) g=0 := by
  classical
  let act := fun σ : ℂ ≃ₐ[ℚ] ℂ => mapEquiv (Fin 8) σ.toRingEquiv
  have witness : ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (g : MvPolynomial (Fin 8) ℂ), g∈I ∧ g.totalDegree≤e ∧ act σ g∉I := by
    by_contra! preserved
    have sub (σ) : I.map (act σ).toRingHom≤I := by
      apply Ideal.map_le_iff_le_comap.mpr
      have prime := Ideal.comap_isPrime (act σ).toRingHom I
      rw [←defined] at ⊢
      conv_rhs => rw [defined]
      exact prime.radical_le_iff.mpr (Ideal.span_le.mpr fun g hg => preserved σ g hg.1 hg.2)
    apply moves
    intro σ
    apply le_antisymm _ (sub σ)
    intro x hx
    have hy : (act σ).symm x∈I := Ideal.map_le_iff_le_comap.mp (sub σ.symm) hx
    exact (act σ).apply_symm_apply x ▸ Ideal.mem_map_of_mem _ hy
  obtain ⟨σ,g,mem,deg,live⟩ := witness
  refine ⟨act σ g,?_,live,fun p hit => (gridChartEvalConjugate vars a b p σ g).trans (by rw [hit g mem,map_zero])⟩
  change (MvPolynomial.map σ.toRingHom g).totalDegree≤e
  rwa [totalDegree,support_map_of_injective g σ.injective]

/-- On a moved component the conjugate cut forces the selected child
to drop as soon as the stage contains a set of defining equations. -/
theorem gridChartMovedParentDrop {ι : Type*} {d r : ℕ} (G : GridChartTree ι d) (u : G.box)
    (i : ℕ) (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V))
    (defined : (Ideal.span {g : MvPolynomial (Fin 8) ℂ | g∈C.1 ∧ g.totalDegree≤G.degree i}).radical=C.1)
    (moves : ¬∀ σ : ℂ ≃ₐ[ℚ] ℂ,C.1=C.1.map (mapEquiv (Fin 8) σ.toRingEquiv).toRingHom)
    (spanCols : ∀ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤G.degree i →
      ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=g) :
    let plan := chartTreePlan G
    let W := patchBlockKernel plan u i (some C,V) blocks
    let next := patchResidueNext plan u i (some C,V) W
    ∃ child,next.1=some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1<affineDimension C.1 := by
  obtain ⟨C',same,prime,dim,deg,_,_,hit⟩ := state
  obtain rfl := Option.some.inj same
  obtain ⟨g,small,proper,zero⟩ := gridParentConjugateCut C.1 _ defined moves G.vars G.a G.b
  obtain ⟨v,eqn⟩ := spanCols g small
  apply (gridChartDropOfSection G u i C V blocks prime dim deg hit g proper v
    (by rw [eqn,sub_self]; exact C.1.zero_mem) ?_).2
  exact fun z _ patch _ => zero _ patch.1

/-- The inherited affine degree budget suffices for the conjugate cut on
the actual parent. It bounds the degrees before the rows are selected. -/
theorem gridChartMovedParentDropOfDegree {ι : Type*} {d r : ℕ} (G : GridChartTree ι d) (u : G.box)
    (i : ℕ) (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ)
    (state : gridChartStateAt G i u (some C,V)) (room : gridTreeDegree G i ≤ G.degree i)
    (moves : ¬∀ σ : ℂ ≃ₐ[ℚ] ℂ,C.1=C.1.map (mapEquiv (Fin 8) σ.toRingEquiv).toRingHom)
    (spanCols : ∀ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤G.degree i →
      ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=g) :
    let plan := chartTreePlan G
    let W := patchBlockKernel plan u i (some C,V) blocks
    let next := patchResidueNext plan u i (some C,V) W
    ∃ child,next.1=some child ∧ gridChartStateAt G (i+1) u next ∧ affineDimension child.1<affineDimension C.1 := by
  have ⟨C',same,prime,_,deg,_,_,_⟩ := state
  obtain rfl := Option.some.inj same
  let _ : C.1.IsPrime := prime
  exact gridChartMovedParentDrop G u i C V blocks state
    (chartEquationDegree C.1 (G.degree i) (deg.trans (by exact_mod_cast room))) moves spanCols

/-- In the actual class, either a conjugate equation or an incidence cubic
cuts the parent, or its own generic point gives the branch for the window estimates. -/
theorem gridChartResolveParent {K : Type} [Field K] [NumberField K] (T : IntegralEmbeddingChart K 5)
    (f : IntPoly) (hF : IrreducibleQuintic f) (θ : 𝓞 K) (model : RootModel f θ) (μ : ℕ) (pos : 0<μ)
    {ι : Type*} {d r : ℕ} (G : GridChartTree ι d) (u : G.box) (i : ℕ) (C : GridChartPiece)
    (V : Submodule ℂ (Fin d → ℂ)) (blocks : Fin r → Finset ℕ) (l b : Fin 5) [C.1.IsPrime]
    (state : gridChartStateAt G i u (some C,V)) (room : max 3 (gridTreeDegree G i)≤G.degree i)
    (spanCols : ∀ g : MvPolynomial (Fin 8) ℂ,g.totalDegree≤G.degree i →
      ∃ v,Fintype.linearCombination ℂ (G.columns i C) v=g)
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
  by_cases stable : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,C.1=C.1.map (mapEquiv (Fin 8) σ.toRingEquiv).toRingHom
  · exact gridChartIncidenceStep T f hF θ model μ pos G u i C V blocks l b state
      ((le_max_left ..).trans room) spanCols stable rows
  · exact Or.inl (gridChartMovedParentDropOfDegree G u i C V blocks state ((le_max_right ..).trans room) stable spanCols)

/-- The degree at each stage can meet both the inherited budget and any
geometric degree requirement specified in terms of that budget. -/
theorem gridChartStageDegrees (h initial : ℕ) (required : ℕ → ℕ → ℕ) :
    ∃ degree : ℕ → ℕ, ∀ i, let cap := pathDegreeBudget 8 degree 0 h initial i
      max 3 cap ≤ degree i ∧ required i cap ≤ degree i := by
  let cap : ℕ → ℕ := Nat.rec initial (fun i e =>
    patchDegreeBudget 8 0 h (kernelDegreeBudget (max (max 3 e) (required i e)) h e))
  let degree : ℕ → ℕ := fun i => max (max 3 (cap i)) (required i (cap i))
  have eq (i) : pathDegreeBudget 8 degree 0 h initial i = cap i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pathDegreeBudget,ih]
  exact ⟨degree,fun i => by dsimp only; rw [eq]; exact ⟨le_max_left ..,le_max_right ..⟩⟩

end
end SquareFreeQuintic
