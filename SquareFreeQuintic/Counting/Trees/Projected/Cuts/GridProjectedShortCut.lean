/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedNormCut
public import SquareFreeQuintic.Determinant.ShortLattice.GridBlockShortNorm
public import SquareFreeQuintic.Geometry.Hilbert.Affine.AffineHilbertUniform
public import SquareFreeQuintic.Counting.Windows.Budgets.ProjectedBlockBudget

/-! The single-block threshold on the actual cumulative evaluation kernel. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial Module OAI.QuarticPowerFree
open scoped Classical NumberField
noncomputable section

/-- One degree and one starting scale work for every projected base of
bounded affine degree. Above the threshold by a fixed margin, the same
original homogeneous matrix gives a strict cut in the refined tree. -/
theorem gridProjectedShortCut (E : ℕ) (C R γ : ℝ) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (h ρ : ℝ), 0 ≤ ρ → ρ ≤ R →
      ∀ {ι : Type} {d r : ℕ} (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
        (s : GridProjectedNode) (u : T.box) (_label : gridProjectedLabel T L s.1 u = s.2)
        (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
        (_state : gridChartStateAt T i u (some s.1,V))
        (side : Bool) (_drop : gridChartProjectionDropsOne T s.1.1 side)
        (Q : GridProjectedPiece) (_selected : (if side then s.2.2 else s.2.1) = some Q)
        (v : ℤ) (_good : gridChartProjectedGoodAway T L u (some s.1,V) v)
        (W : Matrix (Fin 5) (Fin 5) ℤ) (_unit : IsUnit W.det) (content : ι → ℤ)
        (_live : ∀ z ∈ T.box, content z ≠ 0) (_room : D ≤ T.degree i)
        (_spanCols : ∀ P : MvPolynomial (Fin 8) ℂ, P.totalDegree ≤ T.degree i →
          ∃ c, Fintype.linearCombination ℂ (T.columns i s.1) c = P),
        let J := chartProjectionIdeal s.1.1 (gridChartProjection T side)
        let k := affineDimension J
        let block (z : ι) := if side then (T.dir z).2 else (T.dir z).1
        let primes := cumulativeBlockPrimes A i
        0 < k → k ≤ 4 → k ≤ affineDimension Q.1 →
        ∀ e : ℕ, 0 < e → e ≤ E → affineDegree J = (e:ℚ) →
        projectedBlockThreshold k e h+γ ≤ ρ →
        (∀ p ∈ primes, p.Prime) →
        X^ρ ≤ (↑(∏ p ∈ primes.filter (fun p : ℕ => ¬ (p:ℤ) ∣ v), p) : ℝ) →
        (∀ z ∈ T.box, ∀ j, |(W.mulVec (fun l => content z*(block z).val l) j:ℝ)| ≤ C*X^h) →
        gridProjectedStrictChild T L s u i V A := by
  let K := {k : Fin 5 // 0 < k.val}
  let A := {e : Fin (E+1) // 0 < e.val}
  choose δ positive degrees using (fun (k : K) (e : A) =>
    projectedBlockFiniteBudget 4 k.val.val e.val.val k.property e.property R γ hγ)
  have allDegrees := eventually_all.mpr (fun k : K => eventually_all.mpr (degrees k))
  obtain ⟨D,sizes⟩ := allDegrees.exists
  have scales (k : K) (e : A) := gridBlockShortNormMargin (K := ℚ) D
    (projectedBlockLength 4 k.val.val e.val.val D) k.val.val C (δ k e) hC (positive k e)
  refine ⟨D,?_⟩
  filter_upwards [eventually_all.mpr (fun k : K => eventually_all.mpr (scales k))] with
    X scale h ρ hp hr ι d r T L s u label i V blocks state side drop Q selected v good W unit content live room spanCols
    J k block primes kp k4 full e ep eE deg margin prime product height
  let a := if side then T.b else T.a
  let k' : K := ⟨⟨k,by omega⟩,kp⟩
  let e' : A := ⟨⟨e,by omega⟩,ep⟩
  let ℓ := projectedBlockLength 4 k e D
  obtain ⟨large,_,_,budget⟩ := sizes k' e'
  have entry := scale k' e' h ρ (budget h ρ hp hr margin) _ product
  have current := state
  obtain ⟨B,eqn,primeB,_,_,_,_,_⟩ := current
  obtain rfl := Option.some.inj eqn.symm
  let _ : s.1.1.IsPrime := primeB
  let _ : J.IsPrime := chartProjectionIdealPrime _ _
  have lower : ℓ ≤ finrank ℂ ((totalSpace D).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap) :=
    boundedAffineHilbertLower J e D deg large
  let U := W.map (Int.castRingHom ℂ)
  have hu : IsUnit U.det := by
    change IsUnit (((Int.castRingHom ℂ).mapMatrix W).det)
    rw [← RingHom.map_det]
    exact unit.map (Int.castRingHom ℂ)
  obtain ⟨exponents,hdeg,independent⟩ := gridBlockShortColumnFamily J a U hu D ℓ lower
  let P (j : Fin ℓ) := gridBlockShortColumn (W.map (Int.castRingHom (𝓞 ℚ))) (exponents j)
  let σ : 𝓞 ℚ →+* ℂ := (Rat.castHom ℂ).comp (algebraMap (𝓞 ℚ) ℚ)
  have hom (j : Fin ℓ) : (P j).IsHomogeneous D :=
    hdeg j ▸ gridBlockShortColumnDegree _ _
  have maps (j : Fin ℓ) : MvPolynomial.map σ (P j) = gridBlockShortColumn U (exponents j) := by
    dsimp only [P]
    rw [gridBlockShortColumnMap]
    congr 1
  apply gridProjectedDropOfBlockNorm T L s u label i V blocks state side drop Q selected v good σ content D P hom room spanCols
    kp full prime
  · intro z
    exact live z.val.val (mem_filter.mp z.val.property).1
  · simpa only [maps] using independent
  · intro pick
    let pt (j : Fin ℓ) := (pick j).val.val
    exact entry W (fun j => block (pt j)) (fun j => content (pt j)) exponents hdeg
      (fun j => height (pt j) (mem_filter.mp (pick j).val.property).1)

end
end SquareFreeQuintic
