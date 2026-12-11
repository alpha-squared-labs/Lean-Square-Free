/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Cardinality

/-! Simultaneous choice on an affine chart over an
uncountable field, as used for a sequence of slices. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial

/-- In an affine parameter chart one can avoid a countable family of proper
algebraic conditions simultaneously. The last coordinate avoids a countable
union of finite root sets after specializing the leading coefficients. -/
theorem fibreCentreSimultaneousChoice {k : Type*} [Field k] [Uncountable k] (r : ℕ)
    (P : ℕ → MvPolynomial (Fin r) k) (nonzero : ∀ n, P n ≠ 0) :
    ∃ x : Fin r → k, ∀ n, eval x (P n)≠0 := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0,fun n h => nonzero n ?_⟩
    obtain ⟨c,hc⟩ := MvPolynomial.C_surjective (R := k) (Fin 0) (P n)
    simpa [←hc] using congrArg (C (σ := Fin 0)) h
  | succ r ih =>
    let f (n : ℕ) := MvPolynomial.finSuccEquiv k r (P n)
    have hn (n : ℕ) : f n ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv k r).injective).mpr (nonzero n)
    obtain ⟨x,hx⟩ := ih (fun n => (f n).leadingCoeff) (fun n => Polynomial.leadingCoeff_ne_zero.mpr (hn n))
    let g (n : ℕ) := (f n).map (eval x)
    have gn (n : ℕ) : g n ≠ 0 := by
      intro h
      apply hx n
      change (eval x) ((f n).coeff (f n).natDegree)=0
      rw [←Polynomial.coeff_map,show (f n).map (eval x)=0 from h,Polynomial.coeff_zero]
    let bad := ⋃ n, {y : k | (g n).IsRoot y}
    have countable : bad.Countable := Set.countable_iUnion fun n => (Polynomial.finite_setOfPred_isRoot (gn n)).countable
    obtain ⟨y,hy⟩ := (Set.ne_univ_iff_exists_notMem bad).mp (fun eqn => Set.not_countable_univ (eqn ▸ countable))
    refine ⟨Fin.cons y x,fun n van => hy (Set.mem_iUnion.mpr ⟨n,?_⟩)⟩
    rwa [eval_eq_eval_mv_eval'] at van

end SquareFreeQuintic
