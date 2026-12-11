/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Charts.ChartTree

/-! The bounded affine column spaces and their actual parent-class kernels. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section

/-- Choose one number of columns before the path. At every stage degree
up to the cap the columns span all polynomials of the allowed degree. -/
theorem gridStageColumnFamily (cap : ℕ) :
    ∃ d : ℕ, ∃ cols : ℕ → Fin d → MvPolynomial (Fin 8) ℂ,
      (∀ t j,(cols t j).totalDegree≤t) ∧ ∀ t≤cap, ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree≤t →
        ∃ v : Fin d → ℂ, Fintype.linearCombination ℂ (cols t) v=f := by
  classical
  let S := simplexExponents 8 cap
  let index := (Fintype.equivFinOfCardEq (show Fintype.card ↥S=S.card by simp)).symm
  let col (t : ℕ) (m : Fin 8 →₀ ℕ) : MvPolynomial (Fin 8) ℂ := if m.degree≤t then monomial m 1 else 0
  refine ⟨S.card,fun t j => col t (index j).val,?_,?_⟩
  · intro t j
    dsimp [col]; split_ifs with h
    · exact (totalDegree_monomial_le ..).trans h
    · simp
  intro t small f deg
  let v := fun j => f.coeff (index j).val
  refine ⟨v,?_⟩
  rw [Fintype.linearCombination_apply]
  calc
    _ = ∑ m : S,f.coeff m.val • col t m.val := Fintype.sum_equiv index _ _ (fun _ => rfl)
    _ = ∑ m ∈ S,f.coeff m • col t m := S.sum_coe_sort (fun m => f.coeff m • col t m)
    _ = ∑ m ∈ f.support,monomial m (f.coeff m) := by
      have incl : f.support ⊆ S := fun m hm => (mem_simplexExponents m).mpr ((le_totalDegree hm).trans (deg.trans small))
      have outside (i) (_ : i∈S) (hi : i∉f.support) : f.coeff i • col t i=0 := by
        simp [notMem_support_iff.mp hi]
      rw [←sum_subset incl outside]
      apply sum_congr rfl
      intro i hi
      have smallDeg : i.degree ≤ t := (le_totalDegree hi).trans deg
      simp [col,smallDeg,smul_monomial]
    _ = f := f.as_sum.symm

/-- A section through the entire cumulative class gives a member of the
kernel used to choose the next patch. Congruence on the parent component
allows any representative in its bounded affine column space. -/
theorem gridChartDropOfSection {ι : Type*} {d r : ℕ} (T : GridChartTree ι d) (u : T.box) (i : ℕ)
    (C : GridChartPiece) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (prime : C.1.IsPrime) (dim : affineDimension C.1≤T.dimension) (deg : affineDegree C.1≤gridTreeDegree T i)
    (hit : onGridPatch T.vars T.a T.b C.1 C.2 (T.dir u)) (f : MvPolynomial (Fin 8) ℂ) (proper : f∉C.1)
    (v : Fin d → ℂ) (rep : Fintype.linearCombination ℂ (T.columns i C) v-f∈C.1)
    (zero : ∀ z ∈ T.box, onGridPatch T.vars T.a T.b C.1 C.2 (T.dir z) →
      pairedResidueClass (cumulativeBlockPrimes A i) (T.dir u) (T.dir z) →
      eval (gridAffineRatios T.vars T.a T.b (T.dir z)) f=0) :
    let D := chartTreePlan T
    let W := patchBlockKernel D u i (some C,V) A
    let next := patchResidueNext D u i (some C,V) W
    v∈W ∧ ∃ q, next.1=some q ∧ gridChartStateAt T (i+1) u next ∧ affineDimension q.1<affineDimension C.1 := by
  intro D W next
  have member : v∈W := by
    change v∈cellKernel _ _
    simp only [cellKernel,Submodule.mem_iInf,LinearMap.mem_ker]
    rintro z ⟨hz,patch,cls⟩
    have same := patch.1 _ rep
    rw [map_sub,sub_eq_zero] at same
    rw [gridChartEvaluation T i C z hz,same,zero z hz patch cls,mul_zero]
  have outside : ¬gridChartCuts T i C W⊆C.1 := by
    intro incl
    have mem := incl (show Fintype.linearCombination ℂ (T.columns i C) v∈gridChartCuts T i C W from ⟨v,member,rfl⟩)
    exact proper (by simpa using C.1.sub_mem mem rep)
  obtain ⟨q,eqn,state,_,_,_,drop⟩ := gridChartNext T u i C V A prime dim deg hit
  exact ⟨member,q,eqn,state,drop outside⟩

end
end SquareFreeQuintic
