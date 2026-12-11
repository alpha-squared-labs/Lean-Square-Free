/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSliceBasis
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChowNorm
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreLimit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Fixed-chart determinant identities for the common
sections of moving projective cycles and their limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem cycleAdd (u v : (Fin 2 → ℂ) →₀ ℕ) :
    fibreCentreCycleForm (u+v)=fibreCentreCycleForm u * fibreCentreCycleForm v :=
  Finsupp.prod_add_index' (fun z => pow_zero (fibreCentrePointForm z)) (fun _ _ _ => pow_add ..)

private theorem cycleMultiple (n : ℕ) (w : (Fin 2 → ℂ) →₀ ℕ) :
    fibreCentreCycleForm (n • w) = (fibreCentreCycleForm w)^n := by
  induction n with
  | zero => simp [fibreCentreCycleForm]
  | succ n ih => rw [succ_nsmul,cycleAdd,ih,pow_succ]

private theorem cycleSum {ι : Type} [Fintype ι] (n : ι → ℕ) (w : ι → (Fin 2 → ℂ) →₀ ℕ) :
    fibreCentreCycleForm (∑ a,n a • w a) = ∏ a,(fibreCentreCycleForm (w a))^(n a) := by
  calc
    _ = ∏ a,fibreCentreCycleForm (n a • w a) := (Finsupp.prod_finsetSum_index
      (fun z => pow_zero (fibreCentrePointForm z)) (fun _ _ _ => pow_add ..)).symm
    _ = _ := prod_congr rfl (fun a _ => cycleMultiple ..)

/-- A common affine two-plane supplies the slice data used by the strict
centre bound. The geometric hypotheses are proper finite sections, isolation
of the component plane and the projective restriction/determinant identities
on the same plane. Both point multiplicities are conclusions. -/
theorem fibreCentreSliceOfNorms {ι : Type} [Fintype ι] (planes : Finset ι) (weight : ι → ℕ)
    (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (transverse : o (i.succAbove (k.succAbove h)) ≠ ∑ v, d v*o (i.succAbove (k.succAbove (h.succAbove v))))
    (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)] (x : ∀ n, Fin 5 → K n)
    (m q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (ideals : ι → Ideal A₅) (component : ∀ a∈planes, ideals a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom) :
    let B := fibreCentreAffineCut c b
    let H := fibreCentrePlaneChart k h B (fibreCentreLinearNormal d)
    let G := fibreCentreProjectiveSection i k h B d
    let r := aeval (R := ℂ) (fibreCentreLineRestriction (fibreCentreSliceBasis i k h c b d))
    let S (n : ℕ) := (RingHom.ker (fibreBoundaryBaseEvaluation (x n) i).toRingHom).map H.toRingHom
    let T (a : ι) := (ideals a).map G.toRingHom
    (∀ᶠ n in atTop, fibreBoundaryPivotWeight (x n) i {a | a≠k} 1 m ∧ Module.Finite ℂ (A₂ ⧸ S n) ∧
      ∃ scale : ℂ, ∀ u, eval u (r (P n).val) = scale * Algebra.norm ℂ (Ideal.Quotient.mk (S n) (fibreCentreDualEquation u))) →
    (∀ a, Module.Finite ℂ (A₂ ⧸ T a)) →
    (∀ a, a∉planes → ¬ T a ≤ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)}) →
    (∃ scale : ℂ, scale≠0 ∧ ∀ u, eval u (r Q.val) = scale *
      ∏ a, (Algebra.norm ℂ (Ideal.Quotient.mk (T a) (fibreCentreDualEquation u)))^(weight a)) →
    Nonempty (FibreCentreSliceData q m P Q (∑ a∈planes, weight a)) := by
  classical
  intro B H G r S T source finite away limit
  obtain ⟨scale,nz,det⟩ := limit
  have cycles (a : ι) := @fibreCentreAffineCycle 2 (T a) (finite a)
  choose w len deg using cycles
  refine ⟨⟨fibreCentreSliceBasis i k h c b d,0,∑ a,weight a • w a,scale,nz,?_,?_,?_⟩⟩
  · change r Q.val=C scale * fibreCentreCycleForm (∑ a,weight a • w a)
    apply MvPolynomial.funext
    intro u
    rw [det,cycleSum,map_mul,eval_C,map_prod]
    congr 1
    apply prod_congr rfl
    intro a _
    let := finite a
    rw [map_pow,fibreCentreCycleFormNorm (T a) (w a) (len a)]
  · filter_upwards [source] with n hn
    obtain ⟨sm,fin,t,eqn⟩ := hn
    have through : fibreCentreLinearNormal d∈fibreCentreOrigin 2 ℂ := by
      apply Ideal.sum_mem
      intro v _
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v,rfl⟩)
    exact fibreCentrePivotNormFactor (x n) i k m sm h B _ through (r (P n).val) t fin eqn
  · exact fibreCentreLimitPlaneWeight planes weight o i k h B d transverse ideals component away w (fun a => len a 0)

end
end SquareFreeQuintic
