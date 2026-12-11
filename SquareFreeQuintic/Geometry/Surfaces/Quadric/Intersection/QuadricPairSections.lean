/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreFilterRegularDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertColon
import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCoordinatePairDegree
import Mathlib.Tactic

/-! Degree two of the pairwise coordinate intersections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "A" => MvPolynomial (Fin 5) ℂ

private theorem coordinatePairCutDimension (J : Ideal A) [J.IsPrime]
    (hom : ∀ F ∈ J, ∀ n, homogeneousComponent n F ∈ J)
    (i j : Fin 5) (dim : affineDimension J = 3) (live : X i ∉ J)
    (upper : affineDimension (J ⊔ Ideal.span {X i,X j}) ≤ 1) :
    affineDimension (J ⊔ Ideal.span {X i,X j}) = 1 := by
  let M := J ⊔ Ideal.span {X i}
  let N := M ⊔ Ideal.span {X j}
  let W := M.colon {X j}
  have cutEq : N = J ⊔ Ideal.span {X i,X j} := by simp [N, M, Ideal.span_insert, sup_assoc]
  have homM := fibreCentreLinearCutHomogeneous J hom (X i) (isHomogeneous_X ℂ i)
  have reg : fibreCentreFilterRegular J (X i) := by
    refine ⟨0, fun _ _ F _ mem => ?_⟩
    exact (inferInstance : J.IsPrime).mem_or_mem mem |>.resolve_right live
  have dimM : affineDimension M = 2 :=
    (fibreCentreFilterRegularDegree J hom (X i) (isHomogeneous_X ℂ i) reg
      (h := 2) (by decide) dim).1
  let H := coordinateHilbert M
  let E := H - Polynomial.taylor (-1) H
  have degreeE : E.natDegree = 1 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (hilbert_difference_degree H (-1) 1 dimM.le)
    have lead : H.coeff 2 ≠ 0 := by
      rw [← show H.natDegree = 2 from dimM, Polynomial.coeff_natDegree]
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro eq
      have bad := dimM
      change H.natDegree = 2 at bad
      rw [eq, Polynomial.natDegree_zero] at bad
      omega
    rw [hilbert_difference_coeff H 1 1 dimM.le]
    exact mul_ne_zero (by norm_num) lead
  have translate : Polynomial.taylor 1 E = Polynomial.taylor 1 H - H := by
    simp [E, map_sub, Polynomial.taylor_taylor]
  have eq := fibreCentreHilbertColonPolynomial M homM (isHomogeneous_X ℂ j)
  have increase : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono Nat.le_succ tendsto_id
  have pos : ∀ᶠ n : ℕ in atTop, 0 ≤ (Polynomial.taylor 1 E).eval (n:ℚ) := by
    filter_upwards [coordinateHilbert_eventually M, increase.eventually (coordinateHilbert_eventually M)]
      with n atN plus
    have inc := fibreCentreGradedIncrement M homM n
    change fibreCentreHilbert M n + _ = fibreCentreHilbert M (n+1) at inc
    have le : fibreCentreHilbert M n ≤ fibreCentreHilbert M (n+1) := by omega
    rw [translate, Polynomial.eval_sub, Polynomial.taylor_eval, ← Nat.cast_one, ← Nat.cast_add]
    rw [show H.eval (n:ℚ) = (fibreCentreHilbert M n:ℚ) from atN.symm,
      show H.eval ((n+1:ℕ):ℚ) = (fibreCentreHilbert M (n+1):ℚ) from plus.symm]
    exact sub_nonneg.mpr (by exact_mod_cast le)
  have low : ∀ᶠ n : ℕ in atTop, (Polynomial.taylor 1 E).eval (n:ℚ) ≤
      (Polynomial.taylor 1 (coordinateHilbert N)).eval (n:ℚ) := by
    filter_upwards [coordinateHilbert_eventually M, coordinateHilbert_eventually W] with n atM atW
    have le : (coordinateHilbert W).eval (n:ℚ) ≤ H.eval (n:ℚ) := by
      rw [← atW, show H.eval (n:ℚ) = (fibreCentreHilbert M n:ℚ) from atM.symm]
      exact_mod_cast quotient_hilbert_le M W Ideal.le_colon n
    have h := congrArg (fun f : Polynomial ℚ => f.eval (n:ℚ)) eq
    simp only [Nat.cast_one, Polynomial.eval_add] at h
    rw [translate, Polynomial.eval_sub]
    change (Polynomial.taylor 1 H).eval (n:ℚ) = (Polynomial.taylor 1 (coordinateHilbert N)).eval (n:ℚ) +
      (coordinateHilbert W).eval (n:ℚ) at h
    linarith
  have lower := natDegree_le_of_eventually_nat_eval_bounds _ _ pos low
  rw [Polynomial.natDegree_taylor, Polynomial.natDegree_taylor, degreeE] at lower
  exact le_antisymm upper (cutEq ▸ lower)

/-- The two coordinate cuts on the actual quadric have total local
intersection degree two, with their local contributions retained. -/
theorem quadricLeftCoordinatePairDegree {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (i j : Fin 5) (apart : i ≠ j) :
    let J := fibreCentreSurfaceIdeal D.a
    let N := J ⊔ Ideal.span {X i,X j}
    affineDimension N = 1 ∧ ∃ T : Finset (PrimeSpectrum A),
      (∀ p, p ∈ T ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1) ∧
      (∀ p ∈ T, 0 ≤ conePairLocalEuler J (X i) (X j) p) ∧
      ∑ p ∈ T, (conePairLocalEuler J (X i) (X j) p : ℚ) * affineDegree p.asIdeal = 2 := by
  intro J N
  have hom := fibreCentreSurfaceHomogeneous D.a
  obtain ⟨dimJ, degJ⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 2 (by decide) degree
  have live : X i ∉ J := by
    rw [show J = fibreCentreSurfaceIdeal D.a from rfl, fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ i),
      aeval_X]
    exact (D.unitCoords i).1
  have reg : J.colon {X i} = J :=
    le_antisymm (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem
      (Submodule.mem_colon_singleton.mp h) |>.resolve_right live) Ideal.le_colon
  have dimN := coordinatePairCutDimension J hom i j dimJ live
    (quadricLeftNoCommonCoordinateCurve D full degree i j apart)
  have cutEq : N = (J ⊔ Ideal.span {X i}) ⊔ Ideal.span {X j} := by
    simp only [N, Ideal.span_insert, sup_assoc]
  obtain ⟨T, top, _, sum⟩ := fibreCentrePairDegree J hom (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ j)
    reg dimJ (cutEq ▸ dimN)
  refine ⟨dimN, T, fun p => ?_, fun p hp => ?_, sum.symm.trans degJ⟩
  · rw [cutEq]
    exact top p
  · obtain ⟨incl, dimP⟩ := (top p).mp hp
    have incl' : N ≤ p.asIdeal := by rw [cutEq]; exact incl
    exact conePairLocalEulerNonneg J _ _ p (topMinimal (show affineDimension N = 1 from dimN) incl' dimP)

end
end SquareFreeQuintic
