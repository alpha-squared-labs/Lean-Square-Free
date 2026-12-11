/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.MovingPairedSections
public import SquareFreeQuintic.Geometry.Projections.PairedProjectionDegree

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Submodule MvPolynomial
noncomputable section
universe u

/-- The field-degree version with actual independent polynomial columns at
the generic point. With the determinant parameters, requested k and
original Segre-degree bound fixed, the threshold for m precedes the branch.
No restriction is placed on the dimension of a special projection fibre. -/
theorem uniformPairedFieldSectionMargin (r bound a b k : ℕ) (hk : 0 < k) (overhead : ℝ)
    (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K)
      (idx : Fin (r+1) ↪ Fin 5) (_ : Algebra.trdeg ℂ K = r) (_ : Algebra.trdeg ℂ (blockField D.a) = r)
      (_ : k ≤ Module.finrank (pairedField D idx) K) (d : ℕ → ℕ) (_ : MixedDegrees D r d)
      (_ : mixedVolume r d 1 1 ≤ bound) (l s : ℕ) (_ : 0 < l+s) (P : BiPoly (r+1)) (_ : sectionEquation D idx P l s)
      (o j : Fin (r+1)) (_ : o ≠ j),
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      let A := m*a
      let B := m*b
      let L := pairedBoundarySection (D.θ ∘ idx) o j
      let F := fun e : FilteredSectionIndex (r+1) A B => L^e.1.val*filteredSectionMonomial e
      let v := fun e => aeval (Sum.elim (D.a ∘ idx) (D.b ∘ idx)) (F e)
      let q := 1/(r:ℝ)
      let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
      jointThreshold r (V 1 t) h ξ (filtrationMean V t) w Dξ/(k:ℝ)^q < ρ →
        ∃ T ⊆ filteredSectionMenu (r+1) A B,
          (∀ e ∈ T, bidegree (F e) A B) ∧ T.card = biHilbert (D.a ∘ idx) (D.b ∘ idx) A B ∧
          (∃ u z : Fin k → Fin (k-1) → Fin 5, LinearIndependent ℂ
            (fun p : (↥T) × Fin k => v p.1.val*((∏ i, D.a (u p.2 i))*(∏ i, D.b (z p.2 i))))) ∧
          (k:ℝ)*((T.card:ℝ)*A*h-ξ*(∑ e ∈ T, (e.1.val:ℝ)) + (T.card:ℝ)*overhead -
            ((c⁻¹)^q*(T.card:ℝ)^(q+1)/(q+1)-(T.card:ℝ)*((r:ℝ)*w+(1-ξ)+2))) <
              ρ*(monomialWeight r (k*T.card):ℝ) := by
  filter_upwards [uniformPairedMultiplicityBudget.{u} r bound a b k hk overhead hr ha hb h ξ w Dξ ρ hξ hw hD]
    with m cut K _ _ D idx dim left degree d hm cap l s pos P eqn o j diff V t A B L F v q c strict
  have ⟨hl,hs⟩ := pairedEquationDegreeBounds D hr idx dim left hm eqn cap
  have budget := cut K D idx l s hl hs pos P eqn strict
  obtain ⟨T,sub,ind,pol,card,space,_,orders⟩ := branchFilteredSectionBasis D idx o j diff A B
  obtain ⟨u,z,boost⟩ := pairedFieldIndependentColumns (σ := ↥T) D idx dim left k degree
  refine ⟨T,sub,pol,card,⟨u,z,boost A B (fun i => v i.val) ind ?_⟩,?_⟩
  · intro i
    rw [← space]
    exact subset_span ⟨i.val,i.property,rfl⟩
  · rw [← Nat.cast_sum,orders,Nat.cast_sum,card]
    exact budget

end
end SquareFreeQuintic
