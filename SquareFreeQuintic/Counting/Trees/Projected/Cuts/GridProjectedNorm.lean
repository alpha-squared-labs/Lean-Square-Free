/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTree
public import SquareFreeQuintic.Determinant.Residues.GridBlockDeterminant
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting

/-! The good-prime norm lower bound on a full-dimensional projected label. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical NumberField

variable {ι : Type*} {d : ℕ}

/-- A selected projected piece of the full positive base dimension has
the ideal of the original projection. Its integral patch equations thus
vanish everywhere on that projection. -/
theorem gridProjectedFullPiece (T : GridChartTree ι d) (L : GridChartProjectionCovers T)
    (s : GridProjectedNode) [s.1.1.IsPrime] (e : ℕ) (degree : affineDegree s.1.1 ≤ e)
    (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (side : Bool) (drop : gridChartProjectionDropsOne T s.1.1 side) (Q : GridProjectedPiece)
    (selected : (if side then s.2.2 else s.2.1) = some Q) :
    let J := chartProjectionIdeal s.1.1 (gridChartProjection T side)
    0 < affineDimension J → affineDimension J ≤ affineDimension Q.1 →
      Q.1 = J ∧ Q.2.On Q.1 := by
  intro J positive full
  have found := (gridProjectedSelectedLabel T L s u label side drop).trans selected
  have spec := L.valid s.1.1 side e degree drop
  obtain ⟨_,inside,dim,_,onQ,_⟩ := spec.2.1 Q (List.mem_of_find?_eq_some found)
  have sameDim : affineDimension Q.1 = affineDimension J := le_antisymm dim full
  have succ : affineDimension J = (affineDimension J - 1)+1 := by omega
  exact ⟨(prime_same_dimension_eq J Q.1 inside succ (sameDim.trans succ)).symm,onQ⟩

/-- The product over primes avoiding the joint obstruction gives with
the projected base dimension for the original integral block rows. -/
theorem gridProjectedBlockNorm {K : Type*} [Field K] [NumberField K] {ℓ : ℕ}
    (T : GridChartTree ι d) (L : GridChartProjectionCovers T) (s : GridProjectedNode)
    [s.1.1.IsPrime] (e : ℕ) (degree : affineDegree s.1.1 ≤ e) (u : T.box)
    (label : gridProjectedLabel T L s.1 u = s.2) (V : Submodule ℂ (Fin d → ℂ))
    (side : Bool) (drop : gridChartProjectionDropsOne T s.1.1 side) (Q : GridProjectedPiece)
    (selected : (if side then s.2.2 else s.2.1) = some Q)
    (v : ℤ) (good : gridChartProjectedGoodAway T L u (some s.1,V) v)
    (pts : Fin ℓ → T.box)
    (centre : ∀ f ∈ s.1.1, eval (gridAffineRatios T.vars T.a T.b (T.dir u)) f = 0)
    (rows : ∀ i, ∀ f ∈ s.1.1, eval (gridAffineRatios T.vars T.a T.b (T.dir (pts i))) f = 0)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime)
    (same : ∀ i, pairedResidueClass S (T.dir u) (T.dir (pts i)))
    (content : Fin ℓ → ℤ) (D : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5) (𝓞 K))
    (hom : ∀ j, (P j).IsHomogeneous D) :
    let J := chartProjectionIdeal s.1.1 (gridChartProjection T side)
    let block (w : ι) := if side then (T.dir w).2 else (T.dir w).1
    let M := gridBlockSectionMatrix (fun i => block (pts i)) content P
    0 < affineDimension J → affineDimension J ≤ affineDimension Q.1 → M.det ≠ 0 →
    (∏ p ∈ S.filter (fun p : ℕ => ¬ (p : ℤ) ∣ v), p)^
        (Module.finrank ℚ K * monomialWeight (affineDimension J) ℓ) ≤
      (Algebra.norm ℤ M.det).natAbs := by
  intro J block M positive full nz
  have found := (gridProjectedSelectedLabel T L s u label side drop).trans selected
  obtain ⟨base,onQ⟩ := gridProjectedFullPiece T L s e degree u label side drop Q selected positive full
  obtain ⟨C,sel,tests⟩ := good
  obtain rfl := Option.some.inj sel.symm
  obtain ⟨Q',sel',tests'⟩ := tests side drop
  have eqQ : Q' = Q := Option.some.inj (sel'.symm.trans found)
  subst Q'
  let a := if side then T.b else T.a
  have ratio {F : Type} [Field F] (w : ι) : gridBlockAffineRatios (F := F) a (block w) =
      gridAffineRatios T.vars T.a T.b (T.dir w) ∘ gridChartProjection T side := by
    funext j
    cases side <;> simp [a,block,gridBlockAffineRatios,gridAffineRatios,gridChartProjection,Function.comp_def]
  have equations (w : ι)
      (onParent : ∀ f ∈ s.1.1, eval (gridAffineRatios T.vars T.a T.b (T.dir w)) f = 0)
      (j : ↥(Q.2.freeᶜ)) :
      eval (gridBlockAffineRatios a (block w)) (map (Int.castRingHom ℂ) (Q.2.equations j)) = 0 := by
    rw [ratio (F := ℂ) w,← eval_rename]
    apply onParent
    change map (Int.castRingHom ℂ) (Q.2.equations j) ∈ chartProjectionIdeal s.1.1 (gridChartProjection T side)
    rw [← base]
    exact onQ.2.1 j
  let U := S.filter (fun p : ℕ => ¬ (p : ℤ) ∣ v)
  have prime' (p : ℕ) (hp : p ∈ U) := prime p (mem_filter.mp hp).1
  apply determinantNormLowerBound _ _ _ nz
  rw [Nat.cast_prod,← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq pq
    have cop := (Nat.coprime_primes (prime' p hp) (prime' q hq)).mpr pq
    have hc : IsCoprime (p : 𝓞 K) (q : 𝓞 K) :=
      by simpa only [map_natCast] using cop.isCoprime.map (Int.castRingHom (𝓞 K))
    exact hc.pow_left.pow_right
  · intro p hp
    let _ : Fact p.Prime := ⟨prime' p hp⟩
    obtain ⟨left,right,_,minor⟩ := tests' p (mem_filter.mp hp).2
    have axis : gridResidueVector p (block u) a ≠ 0 := by
      cases side
      · exact left
      · exact right
    have sameBlock (j : Fin ℓ) : gridProjectiveResidue p (block u) = gridProjectiveResidue p (block (pts j)) := by
      have h := same j p (mem_filter.mp hp).1 (prime' p hp)
      cases side
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    exact gridBlockDeterminantDvd positive Q.2 (onQ.1.trans (congrArg affineDimension base)) a
      (block u) (fun j => block (pts j)) sameBlock axis (equations u centre)
      (fun j => equations (pts j) (rows j)) (by rwa [ratio (F := ZMod p) u]) content D P hom

end
end SquareFreeQuintic
