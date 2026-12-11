/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbert
import Mathlib.Tactic

/-! A common finite polynomial cutoff for all affine slices of a fixed length. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

/-- Equality of consecutive degree cutoffs forces the affine coordinate
filtration to contain the whole quotient, even before finiteness is known. -/
theorem fibreCentreCutoffStabilizes {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) (n : ℕ) :
    let q := Ideal.Quotient.mkₐ ℂ I
    let W := fun d => (totalSpace d).map q.toLinearMap
    W n=W (n+1) → W n=⊤ := by
  intro q W eqn
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  change q p∈W n
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,mem_totalSpace.mpr (by simp),rfl⟩
  | add p t hp ht => exact map_add q p t ▸ (W n).add_mem hp ht
  | mul_X p i hp =>
    obtain ⟨t,ht,et⟩ := hp
    rw [eqn]
    refine ⟨t*X i,mem_totalSpace.mpr ((totalDegree_mul ..).trans
      (Nat.add_le_add (mem_totalSpace.mp ht) (totalDegree_X i).le)),?_⟩
    change q (t*X i)=q (p*X i)
    rw [map_mul,map_mul,show q t=q p from et]

/-- Every class in a finite coordinate algebra of length e has a representative
of degree at most e. The cutoff does not depend on the coefficients of its equations. -/
theorem fibreCentreFiniteCutoff {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ))
    [Module.Finite ℂ (MvPolynomial (Fin r) ℂ ⧸ I)] (d : ℕ)
    (size : Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ I)≤d) :
    Function.Surjective ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict (totalSpace d)) := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let W (n : ℕ) := (totalSpace n).map q.toLinearMap
  have mono : Monotone W := fun _ _ hab => Submodule.map_mono fun p hp => mem_totalSpace.mpr ((mem_totalSpace.mp hp).trans hab)
  have grow (n : ℕ) (proper : W n≠⊤) : n≤Module.finrank ℂ (W n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have up := mono (Nat.le_succ n)
      have lt := lt_of_le_of_ne up (fun eqn => proper (eqn ▸ fibreCentreCutoffStabilizes I n eqn))
      have small : W n≠⊤ := fun h => proper (top_unique (h ▸ up))
      exact (Nat.succ_le_succ (ih small)).trans (Submodule.finrank_lt_finrank_of_lt lt)
  have top : W d=⊤ := by
    by_contra h
    exact (Nat.not_lt_of_ge size) ((grow d h).trans_lt (Submodule.finrank_lt h))
  exact LinearMap.range_eq_top.mp (by rw [LinearMap.range_domRestrict]; exact top)

end
end SquareFreeQuintic
