/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryPivotWeights
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryBranchLines
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundarySupport

/-! The common multiplicities on the pivot parameter systems. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter Finset
open Fin.NatCast
open scoped Topology
noncomputable section

/-- All boundary multiplicities, now simultaneously on the actual
pivot charts in which the three incidence equations are expanded. -/
theorem fibreBoundaryBranchPivotWeights {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (x : Fin 5 → K) (side : x = D.a ∨ x = D.b) (e : ℕ) (surface : projectedDegree x 2 e) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (μ : ℕ) (m : Fin 5 → Fin 2 → ℕ),
      let endpt (i : Fin 5) (j : Fin 2) := ρ (i+((j.val+1:ℕ):Fin 5))
      let total := ∑ j : Fin 2, ∑ i : Fin 5, m i j
      (∀ i, fibreBoundaryPivotWeight x i Set.univ 2 μ) ∧
      (∀ i j, fibreBoundaryPivotWeight x (ρ i) {k : Fin 4 | (ρ i).succAbove k ≠ endpt i j} 1 (m i j)) ∧
      (∀ i j, m (i+1) j = m i j) ∧ μ ≤ e/2 ∧ 3*total ≤ 5*e ∧ total ≤ 5*(e/3) := by
  obtain ⟨ρ,c,μ,m,units,scale,vertex,lines,cyclic,_,bounds⟩ := fibreBoundaryBranchMultiplicityBounds D x side e surface
  have nz (i : Fin 5) : x i ≠ 0 := side.elim (fun h => h ▸ (D.unitCoords i).1) (fun h => h ▸ (D.unitCoords i).2)
  have distinct : ∀ (i : Fin 5) (j : Fin 2), i ≠ i+((j.val+1:ℕ):Fin 5) := by decide
  exact ⟨ρ,μ,m,(fun p => fibreBoundaryVertexPivotWeight x c p (nz _) (units _) scale μ (vertex p)),
    (fun i j => fibreBoundaryLinePivotWeight x c units _ _ (ρ.injective.ne (distinct i j)) (nz _) scale (m i j) (lines i j)),cyclic,bounds⟩

/-- The pivot ideal on the generic opposite chart reads the very same
weight as the global cuts, multiplied by the degree of its parameters
to the dimension of the base local ring. -/
theorem fibreBoundaryWeightedParameterLimit {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (e : ℕ) (surface : projectedDegree x 2 e)
    (roots : Fin 5 → ℂ) (distinct : Function.Injective roots)
    (s : Set (Fin 4)) {n : ℕ} (coords : Fin (n+1) ≃ s)
    (contains : RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom ≤
      Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s))
    (μ d h : ℕ) (weight : fibreBoundaryPivotWeight x p s (n-1) μ)
    (hd : 0<d) (hh : 0<h) (o j v : Fin (n+1)) (oj : o≠j) :
    let I := RingHom.ker (fibreBoundaryBaseEvaluation x p).toRingHom
    let A := MvPolynomial (Fin 4) ℂ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → MvPolynomial (Fin 4) ℂ) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let S := Localization.AtPrime P
    let u (i : Fin (n+1)) := algebraMap A S (Ideal.Quotient.mk I (X (coords i).val))
    let t (i : Fin (n+1)) := algebraMap ℂ S (roots (p.succAbove (coords i).val))
    let B := MvPolynomial (Fin n) S
    let R := Localization.AtPrime (fibreBoundaryOppositePrime S (Fin n))
    let f := algebraMap S R
    let b := v.insertNth (1:R) (fun i : Fin n => algebraMap B R (X i))
    let Q := Ideal.span (Set.range fun i =>
      (fibreBoundaryPivotForm (f ∘ t) (fun i => b i^h) d o j i).eval (f ∘ u))
    Tendsto (fun l : ℕ => ((Module.length R (R ⧸ Q^l)).toNat : ℝ)/(l:ℝ)^(n-1)) atTop
      (𝓝 (((μ:ℝ)/(n-1).factorial)*(d:ℝ)^(n-1))) := by
  apply (fibreBoundarySurfaceParameters x p e surface roots distinct s coords contains d h hd hh o j v oj).2
  exact weight.1 contains

end
end SquareFreeQuintic
