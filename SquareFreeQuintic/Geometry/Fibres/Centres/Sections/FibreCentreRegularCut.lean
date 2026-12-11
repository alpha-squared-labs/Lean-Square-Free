/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreProperSection
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Tactic

/-! Choosing a longitudinal translate away from all associated
primes, including embedded points of the first section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- For a fixed function on an affine Noetherian algebra, all but
finitely many translates are non-zero-divisors and avoid all minimal primes. -/
theorem fibreCentreTranslateExceptions {H : Type} [CommRing H] [Algebra ℂ H] [IsNoetherianRing H] (s : H) :
    ∃ E : Set ℂ,E.Finite ∧ ∀ c∉E, s - algebraMap ℂ H c ∈ nonZeroDivisors H ∧
      ∀ J∈minimalPrimes H,s - algebraMap ℂ H c ∉ J := by
  classical
  let S := associatedPrimes H H ∪ minimalPrimes H
  have fin : S.Finite := (associatedPrimes.finite H H).union (minimalPrimes.finite_of_isNoetherianRing H)
  let E (J : Ideal H) := {c : ℂ | s - algebraMap ℂ H c ∈ J}
  have one (J) (hj : J ∈ S) : (E J).Subsingleton := by
    have : J.IsPrime := hj.elim (fun h => h.isPrime) (fun h => h.1.1)
    let f := Ideal.Quotient.mkₐ ℂ J
    have value {c} (hc : c∈E J) : f s = algebraMap ℂ (H ⧸ J) c := by
      have eqn : f (s - algebraMap ℂ H c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
      simpa [sub_eq_zero] using eqn
    intro c hc d hd
    exact (algebraMap ℂ (H ⧸ J)).injective ((value hc).symm.trans (value hd))
  refine ⟨⋃ J∈S,E J,fin.biUnion (fun J hJ => (one J hJ).finite),fun c hc => ?_⟩
  have avoid (J) (hJ : J∈S) : s - algebraMap ℂ H c ∉ J := fun mem =>
    hc (Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion.mpr ⟨hJ,mem⟩⟩)
  refine ⟨?_,fun J hJ => avoid J (Or.inr hJ)⟩
  by_contra bad
  have outside : s - algebraMap ℂ H c ∈ (nonZeroDivisors H : Set H)ᶜ := bad
  rw [←biUnion_associatedPrimes_eq_compl_nonZeroDivisors H] at outside
  obtain ⟨J,hJ⟩ := Set.mem_iUnion.mp outside
  obtain ⟨hJ,mem⟩ := Set.mem_iUnion.mp hJ
  exact avoid J (Or.inl hJ) mem

/-- Successive non-zero-divisor conditions on the original coordinate
rings. Unit cuts and hence empty intersections are allowed. -/
def fibreCentreRegularCuts (I : Ideal A₄) (k : Fin 4) (h : Fin 3) (c : ℂ) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) : Prop :=
  let t := fibreCentreNormalEquation I k h d
  let F := Ideal.span {t}
  t ∈ nonZeroDivisors (A₄ ⧸ I) ∧ Ideal.Quotient.mk F (fibreCentreLongEquation I k c b) ∈ nonZeroDivisors ((A₄ ⧸ I) ⧸ F)

private theorem finiteParallelCut {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (dim : Algebra.trdeg ℂ A ≤ 2) (t : A) (live : t ≠ 0)
    (w : A ⧸ Ideal.span {t}) (avoid : ∀ J ∈ minimalPrimes (A ⧸ Ideal.span {t}), ¬J.IsMaximal → w ∉ J) :
    Module.Finite ℂ ((A ⧸ Ideal.span {t}) ⧸ Ideal.span {w}) :=
  (Module.finite_iff_isArtinianRing ℂ _).mpr (fibreBoundaryArtinianSection dim t live w avoid)

/-- With the slopes fixed and the normal equation nonzero, only finitely
many marked points have to be excluded for a proper double cut by successive
non-zero-divisors. This includes avoidance of embedded associated primes. -/
theorem fibreCentreRegularTranslates (I : Ideal A₄) [I.IsPrime] (dim : Algebra.trdeg ℂ (A₄ ⧸ I) ≤ 2)
    (k : Fin 4) (h : Fin 3) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ) (live : fibreCentreNormalEquation I k h d ≠ 0) :
    ∃ E : Set ℂ,E.Finite ∧ ∀ c∉E,fibreCentreRegularCuts I k h c b d ∧
      Module.Finite ℂ (A₂ ⧸ I.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) := by
  let t := fibreCentreNormalEquation I k h d
  let F := Ideal.span {t}
  let q := Ideal.Quotient.mkₐ ℂ F
  let s := q (fibreCentreLongEquation I k 0 b)
  obtain ⟨E,fin,good⟩ := fibreCentreTranslateExceptions s
  refine ⟨E,fin,fun c hc => ?_⟩
  let w := q (fibreCentreLongEquation I k c b)
  have eqn : w = s - q (algebraMap ℂ (A₄ ⧸ I) c) := by
    simp only [w,s,fibreCentreLongEquation,map_zero,sub_zero,map_sub,AlgHom.commutes]
    abel
  rw [q.commutes] at eqn
  have reg := (good c hc).1
  have avoid := (good c hc).2
  rw [←eqn] at reg
  refine ⟨⟨mem_nonZeroDivisors_of_ne_zero live,reg⟩,fibreCentreFinitePlaneImage I k h c b d ?_⟩
  exact finiteParallelCut dim t live w (fun J hj _ => eqn ▸ avoid J hj)

end
end SquareFreeQuintic
