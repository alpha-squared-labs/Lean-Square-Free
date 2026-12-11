/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedNorm
public import SquareFreeQuintic.Counting.Trees.Projected.Cuts.GridProjectedTreeCuts
import all SquareFreeQuintic.Determinant.Residues.GridBlockDeterminant
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-! Cut the actual cumulative kernel at a full-dimensional projected label. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical NumberField

private theorem gridBlockAxisSectionDegree {R : Type*} [CommRing R] [Nontrivial R] (a : Fin 5)
    (P : MvPolynomial (Fin 5) R) : (gridBlockAxisSection a P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_linear_substitute_le
  intro j
  cases Equiv.swap 0 a j using Fin.cases <;> simp [totalDegree_X]

set_option maxHeartbeats 800000 in
private theorem complexGridBlockSectionRow {F : Type*} [Field F] [CharZero F]
    (a : Fin 5) (u : PrimitiveGridBlock) (axis : u.val a ≠ 0) (s : ℤ)
    (P : MvPolynomial (Fin 5) F) (D : ℕ) (hom : P.IsHomogeneous D) :
    eval (fun j => ((s*u.val j : ℤ) : F)) P =
      ((s*u.val a : ℤ) : F)^D * eval (gridBlockAffineRatios a u) (gridBlockAxisSection a P) := by
  let x (j : Fin 5) : F := (u.val j : F)/(u.val a : F)
  have live : (u.val a : F) ≠ 0 := by exact_mod_cast axis
  have chart : eval (gridBlockAffineRatios a u) (gridBlockAxisSection a P) = eval x P :=
    gridBlockAxisSectionEval a P x (div_self live)
  have coords : ((s*u.val a : ℤ) : F) • x = fun j => ((s*u.val j : ℤ) : F) := by
    funext j
    change ((s*u.val a : ℤ) : F)*((u.val j : F)/(u.val a : F)) = ((s*u.val j : ℤ) : F)
    rw [Int.cast_mul,Int.cast_mul,mul_assoc,mul_comm (u.val a : F),div_mul_cancel₀ _ live]
  rw [chart,← hom.eval_smul,coords]

/-- A strict norm comparison for the one-block homogeneous minors
produces a proper section on the projected base and a strict drop in
the actual child of the refined cumulative class. -/
theorem gridProjectedDropOfBlockNorm {K ι : Type} [Field K] [NumberField K] {d r ℓ : ℕ}
    (T : GridChartTree ι d) (L : GridChartProjectionCovers T) (s : GridProjectedNode)
    (u : T.box) (label : gridProjectedLabel T L s.1 u = s.2)
    (i : ℕ) (V : Submodule ℂ (Fin d → ℂ)) (A : Fin r → Finset ℕ)
    (state : gridChartStateAt T i u (some s.1,V))
    (side : Bool) (drop : gridChartProjectionDropsOne T s.1.1 side) (Q : GridProjectedPiece)
    (selected : (if side then s.2.2 else s.2.1) = some Q)
    (v : ℤ) (good : gridChartProjectedGoodAway T L u (some s.1,V) v)
    (σ : 𝓞 K →+* ℂ) (content : ι → ℤ) (D : ℕ) (P : Fin ℓ → MvPolynomial (Fin 5) (𝓞 K))
    (hom : ∀ j, (P j).IsHomogeneous D) (room : D ≤ T.degree i)
    (spanCols : ∀ f : MvPolynomial (Fin 8) ℂ, f.totalDegree ≤ T.degree i →
      ∃ c, Fintype.linearCombination ℂ (T.columns i s.1) c = f) :
    let G := gridProjectedNodeBox T L s
    let z : G.box := ⟨u,mem_filter.mpr ⟨u.property,label⟩⟩
    let Y := GridChartClass G z i s.1 A
    let J := chartProjectionIdeal s.1.1 (gridChartProjection T side)
    let a := if side then T.b else T.a
    let block (w : ι) := if side then (T.dir w).2 else (T.dir w).1
    let primes := cumulativeBlockPrimes A i
    0 < affineDimension J → affineDimension J ≤ affineDimension Q.1 →
    (∀ p ∈ primes, p.Prime) → (∀ w : Y, content w.val ≠ 0) →
    LinearIndependent ℂ (fun j => Ideal.Quotient.mk J (gridBlockAxisSection a (map σ (P j)))) →
    (∀ pick : Fin ℓ ↪ Y, (Algebra.norm ℤ
      (gridBlockSectionMatrix (fun j => block (pick j).val) (fun j => content (pick j).val) P).det).natAbs <
        (∏ p ∈ primes.filter (fun p : ℕ => ¬ (p : ℤ) ∣ v), p)^
          (Module.finrank ℚ K * monomialWeight (affineDimension J) ℓ)) →
    gridProjectedStrictChild T L s u i V A := by
  intro G z Y J a block primes positive full prime nonzero indep upper
  have valid := state
  obtain ⟨C,sameC,primeC,_,degree,_,_,centre⟩ := valid
  obtain rfl := Option.some.inj sameC.symm
  let _ : s.1.1.IsPrime := primeC
  let F (j : Fin ℓ) := gridBlockAxisSection a (map σ (P j))
  let E : Matrix (Fin ℓ) Y ℂ := fun j w => eval (gridBlockAffineRatios a (block w.val)) (F j)
  have minors (pick : Fin ℓ ↪ Y) : (Matrix.of fun j k => E k (pick j)).det = 0 := by
    let pt (j : Fin ℓ) : T.box := ⟨(pick j).val.val,(mem_filter.mp (pick j).val.property).1⟩
    let M := gridBlockSectionMatrix (fun j => block (pt j)) (fun j => content (pt j)) P
    have zero : M.det = 0 := by
      by_contra nz
      exact (upper pick).not_ge (gridProjectedBlockNorm T L s (gridTreeDegree T i) degree u label V
        side drop Q selected v good pt centre.1 (fun j => (pick j).property.1.1) primes prime
        (fun j => (pick j).property.2) _ D P hom positive full nz)
    let scale (j : Fin ℓ) : ℂ := ((content (pt j) * (block (pt j)).val a : ℤ) : ℂ)^D
    have axis (j : Fin ℓ) : (block (pt j)).val a ≠ 0 := by
      have h := T.axes (pt j) (pt j).property
      cases side
      · exact h.1
      · exact h.2
    have hscale (j : Fin ℓ) : scale j ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast mul_ne_zero (nonzero (pick j)) (axis j))
    have entry : σ.mapMatrix M = Matrix.of (fun j k => scale j * E k (pick j)) := by
      apply Matrix.ext
      intro j k
      change σ (eval (fun t => ((content (pt j) * (block (pt j)).val t : ℤ) : 𝓞 K)) (P k)) =
        scale j * eval (gridBlockAffineRatios a (block (pt j))) (F k)
      rw [← mv_eval_map_at]
      simpa only [Function.comp_def,map_intCast] using
        complexGridBlockSectionRow a (block (pt j)) (axis j) (content (pt j)) (map σ (P k)) D ((hom k).map σ)
    have hz : (σ.mapMatrix M).det = 0 := by rw [← RingHom.map_det,zero,map_zero]
    rw [entry] at hz
    let N : Matrix (Fin ℓ) (Fin ℓ) ℂ := Matrix.of fun j k => E k (pick j)
    change (Matrix.of fun j k => scale j * N j k).det = 0 at hz
    rw [Matrix.det_mul_column scale N] at hz
    exact (mul_eq_zero.mp hz).resolve_left (prod_ne_zero_iff.mpr (fun j _ => hscale j))
  have dependent : ¬ LinearIndependent ℂ E.row := by
    intro independent
    obtain ⟨pick,hpick⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp independent
    exact hpick ((Matrix.det_transpose _).symm.trans (minors pick))
  obtain ⟨c,van,j,live⟩ := Fintype.not_linearIndependent_iff.mp dependent
  let f := ∑ j, c j • F j
  have proper : f ∉ J := by
    intro mem
    have hz : ∑ j, c j • Ideal.Quotient.mk J (F j) = 0 := by
      simpa only [f,← Ideal.Quotient.mkₐ_eq_mk ℂ,map_sum,map_smul] using
        (Ideal.Quotient.eq_zero_iff_mem.mpr mem : Ideal.Quotient.mk J f = 0)
    exact live (Fintype.linearIndependent_iff.mp indep c hz j)
  have df : f.totalDegree ≤ T.degree i := by
    apply mem_totalSpace.mp
    exact (totalSpace (T.degree i)).sum_mem fun j _ =>
      (totalSpace (T.degree i)).smul_mem _ (mem_totalSpace.mpr
        ((gridBlockAxisSectionDegree a _).trans (((hom j).map σ).totalDegree_le.trans room)))
  apply gridProjectedStrictChildOfNodeBox T L s u label i V A state
  apply gridChartProjectedDrop G z i s.1 V A state (gridChartProjection T side) spanCols f df proper
  intro w
  have ratio : gridBlockAffineRatios (F := ℂ) a (block w.val) =
      gridAffineRatios G.vars G.a G.b (G.dir w.val) ∘ gridChartProjection T side := by
    funext k
    cases side <;>
      simp [G,gridProjectedNodeBox,a,block,gridBlockAffineRatios,gridAffineRatios,gridChartProjection,Function.comp_def]
  have hw := congrFun van w
  rw [← ratio]
  simpa only [f,map_sum,MvPolynomial.smul_eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
    smul_eq_mul,Matrix.row,E] using hw

end
end SquareFreeQuintic
