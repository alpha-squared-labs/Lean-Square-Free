/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentrePlanes
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentrePlaneSlice
import Mathlib.Tactic

/-! The final cycle-degree comparison for an all-nonzero centre. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Topology
noncomputable section

/-- In the maximal-multiplicity case a transverse proper slice isolates
the component plane at its chosen point. The original and limit forms
use the same plane and the same normalization of the point coordinates. -/
structure FibreCentreSliceData (d m : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d) (planeWeight : ℕ) where
  basis : Fin 3 → Fin 5 → ℂ
  point : Fin 2 → ℂ
  weights : (Fin 2 → ℂ) →₀ ℕ
  scale : ℂ
  scale_ne : scale≠0
  cycle : aeval (fibreCentreLineRestriction basis) Q.val =
    C scale * ∏ y∈weights.support, fibreCentrePointForm y ^ weights y
  fixed : ∀ᶠ n in atTop, fibreCentrePointForm point ^ m ∣ aeval (fibreCentreLineRestriction basis) (P n).val
  transverse : weights point = planeWeight

/-- Conditional form of the strict centre bound. A proper transverse slice
for each positive coordinate line, and just the total plane-degree budget,
suffice: different lines cannot charge the same component. -/
theorem fibreCentreMultiplicityDrop (e mo : ℕ) (centre : mo≤e)
    (o : Fin 5 → ℂ) (unit : ∀ i,o i≠0) (lines : Finset (Finset (Fin 5)))
    (two : ∀ S∈lines,S.card=2) (m : Finset (Fin 5) → ℕ) (pos : ∀ S∈lines,0<m S)
    (heavy : e < ∑ S∈lines,m S) (w : Submodule ℂ (Fin 5 → ℂ) →₀ ℕ)
    (budget : ∑ L∈w.support,w L ≤ e) (d : ℕ)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (slices : mo=e → ∀ S∈lines, Nonempty (FibreCentreSliceData d (m S) P Q (w (fibreCentrePlane o S)))) :
    mo < e := by
  apply lt_of_le_of_ne centre
  intro maximal
  have bound (S) (hs : S∈lines) : m S ≤ w (fibreCentrePlane o S) := by
    obtain ⟨slice⟩ := slices maximal S hs
    rw [←slice.transverse]
    exact fibreCentreRestrictionWeight d (m S) slice.basis slice.point slice.weights P Q conv
      slice.fixed slice.scale slice.scale_ne slice.cycle
  apply heavy.not_ge
  exact (fibreCentrePlaneWeightSum o unit lines two m w.support w
    (fun S hs => Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((pos S hs).trans_le (bound S hs)))) bound).trans budget

end
end SquareFreeQuintic
