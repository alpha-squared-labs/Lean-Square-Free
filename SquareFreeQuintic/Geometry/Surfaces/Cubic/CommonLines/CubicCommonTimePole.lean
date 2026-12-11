/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonTimePrime
import Mathlib.Tactic

/-! Poles of the time ratio at height-one primes specializing to the first common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem commonLineEndpointCoordinates (e : Equiv.Perm (Fin 5))
    (c z : Fin 5 → ℂ) (live : ∀ j, c j ≠ 0)
    (p : Fin 5) (pivot : z p = 1) (linear : ∑ j, c j * z j = 0)
    (zero₀ : z (e 0) = 0) (zero₁ : z (e 1) = 0) (zero₄ : z (e 4) = 0) :
    z (e 2) ≠ 0 ∧ z (e 3) ≠ 0 := by
  have rel := linear
  rw [← Equiv.sum_comp e (fun j => c j * z j), Fin.sum_univ_castSucc, Fin.sum_univ_four] at rel
  change c (e 0) * z (e 0) + c (e 1) * z (e 1) + c (e 2) * z (e 2) +
    c (e 3) * z (e 3) + c (e 4) * z (e 4) = 0 at rel
  simp only [zero₀, zero₁, zero₄, mul_zero, zero_add, add_zero] at rel
  have notBoth (zero₂ : z (e 2) = 0) (zero₃ : z (e 3) = 0) : False := by
    obtain ⟨j, rfl⟩ := e.surjective p
    have zero : z (e j) = 0 := by fin_cases j <;> assumption
    exact one_ne_zero (pivot.symm.trans zero)
  refine ⟨fun h => notBoth h ?_, fun h => notBoth ?_ h⟩
  · rw [h, mul_zero, zero_add] at rel
    exact (mul_eq_zero.mp rel).resolve_left (live _)
  · rw [h, mul_zero, add_zero] at rel
    exact (mul_eq_zero.mp rel).resolve_left (live _)

set_option maxHeartbeats 1800000 in
/-- At mixed degree six, the ratio of the root-value pencil members
indexed by zero and four has no pole at a DVR of the left chart whose
centre specializes to the first common line. -/
theorem cubicCommonTimeRatioNoPoleAtPrime (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (six : d 1 = 6)
    (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (F : MvPolynomial (Fin 4) ℂ)
    (sections : ∀ k : Fin 5, ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      ∀ z : Fin 5 → ℂ, z (e k) = 0 → (∑ t, c t * z t = 0) →
        aeval (z ∘ cubicCommonPlaneCoordinates e) F =
          z (e (k+1)) * z (e (k+4)) * (A * z (e (k+2)) + B * z (e (k+3))))
    {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [IsDomain R]
    [Algebra ℂ R] [IsDiscreteValuationRing R] [Algebra A R] [IsScalarTower ℂ A R]
    [Algebra R K] [IsScalarTower ℂ R K] [IsFractionRing R K]
    (P : Ideal A) [P.IsPrime] [IsLocalization.AtPrime R P] (notMaximal : ¬ P.IsMaximal)
    (x : Fin 5 → A) (generates : Function.Surjective (aeval (R := ℂ) x)) (p : Fin 5) (xp : x p = 1)
    (ratios : ∀ t, algebraMap R K (algebraMap A R (x t)) = D.a t / D.a p)
    (linear : ∑ t, algebraMap ℂ A (c t) * x t = 0)
    (cubic : aeval (x ∘ cubicCommonPlaneCoordinates e) F = 0)
    (atPoint : A →ₐ[ℂ] ℂ) (inc : P ≤ RingHom.ker atPoint.toRingHom)
    (z₀ : atPoint (x (e 0)) = 0) (z₁ : atPoint (x (e 1)) = 0) :
    cubicTimeRatio D (e 0) (e 4) ∈ (algebraMap R K).range := by
  classical
  let a := IsScalarTower.toAlgHom ℂ A R
  let g := IsScalarTower.toAlgHom ℂ R K
  let red := IsScalarTower.toAlgHom ℂ R (ResidueField R)
  let f := red.comp a
  let w := a ∘ x
  let z := atPoint ∘ x
  let m := maximalIdeal R
  have inPrime (t : A) : t ∈ P ↔ f t = 0 :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R P t).symm.trans (residue_eq_zero_iff _).symm
  have ker : RingHom.ker f.toRingHom = P := by
    ext t
    exact (inPrime t).symm
  have notMax : ¬(RingHom.ker f.toRingHom).IsMaximal := ker.symm ▸ notMaximal
  have trans := affineResidueTranscendental x generates f notMax
  have wrel : ∑ t, algebraMap ℂ R (c t) * w t = 0 := by
    simpa only [w, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero]
      using congrArg a linear
  have wcub : aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 :=
    (comp_aeval_apply (f := x ∘ cubicCommonPlaneCoordinates e) a F).symm.trans
      (by rw [cubic, map_zero])
  have fact (k : Fin 5) :
      ∃ aₖ bₖ : ℂ, bₖ ≠ 0 ∧ ∀ {S : Type} [CommRing S] [Algebra ℂ S] (u : Fin 5 → S),
        (∑ t, algebraMap ℂ S (c t) * u t = 0) →
        aeval (u ∘ cubicCommonPlaneCoordinates e) F = 0 →
        u (e (k+1)) * u (e (k+4)) *
          (algebraMap ℂ S aₖ * u (e (k+2)) + algebraMap ℂ S bₖ * u (e (k+3))) ∈
            Ideal.span {u (e k)} := by
    obtain ⟨aₖ, bₖ, _, bnz, formula⟩ := sections k
    let r := cubicCommonRotation e k
    refine ⟨aₖ, bₖ, bnz, fun u lin cub => ?_⟩
    have rvalue (i : Fin 5) : r i = e (k+i) := rfl
    have form : ∀ v : Fin 5 → ℂ, v (r 0) = 0 → (∑ t, c t * v t = 0) →
        aeval (v ∘ cubicCommonPlaneCoordinates e) F =
          v (r 1) * v (r 4) * (aₖ * v (r 2) + bₖ * v (r 3)) := by
      simpa only [rvalue, add_zero] using formula
    simpa only [rvalue, add_zero] using cubicCommonPlaneFactorMem e r c (live _) F aₖ bₖ form u lin cub
  have onLine (k : Fin 5) (before : k ≠ 3) (h₀ : f (x (e k)) = 0)
      (h₁ : f (x (e (k+1))) = 0) : cubicTimeRatio D (e 0) (e 4) ∈ (algebraMap R K).range := by
    let r := cubicCommonRotation e k
    have rvalue (i : Fin 5) : r i = e (k+i) := rfl
    have h₀' : f (x (r 0)) = 0 := by simpa only [rvalue, add_zero] using h₀
    obtain ⟨ideal, support⟩ := cubicCommonLinePrimeAtPivot r c live x generates linear p xp
      f h₀' h₁ trans
    have paramEq : m = Ideal.span {w (r 0), w (r 1)} := by
      change maximalIdeal R = _
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R, ← ker, ideal, Ideal.map_span,
        Set.image_insert_eq, Set.image_singleton]
      rfl
    have localSupport (t : Fin 5) : w t ∈ m ↔ t = r 0 ∨ t = r 1 :=
      (residue_eq_zero_iff _).symm.trans (support t)
    obtain ⟨aₖ, bₖ, bnz, fct⟩ := fact k
    have hbefore : k ≠ (4 : Fin 5) - 1 := before
    apply cubicCommonTimeRatioAtCommonPrime D full mixed six e known w p (by simp [w, xp])
      ratios c live wrel trans 0 4 k hbefore aₖ bₖ bnz localSupport paramEq
    change w (r 1) * w (r 4) *
      (algebraMap ℂ R aₖ * w (r 2) + algebraMap ℂ R bₖ * w (r 3)) ∈ Ideal.span {w (r 0)}
    simpa only [rvalue, add_zero] using fct w wrel wcub
  by_cases xzero : f (x (e 4)) = 0
  · have zliv : z p = 1 := by simp [z, xp]
    have zrel : ∑ t, c t * z t = 0 := by
      simpa only [z, Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_zero,
        Algebra.algebraMap_self, RingHom.id_apply] using congrArg atPoint linear
    have zfour : z (e 4) = 0 := inc ((inPrime _).mpr xzero)
    obtain ⟨ztwo, zthree⟩ := commonLineEndpointCoordinates e c z live p zliv zrel z₀ z₁ zfour
    obtain ⟨a₄, b₄, bnz, factor⟩ := fact 4
    let L := algebraMap ℂ A a₄ * x (e 1) + algebraMap ℂ A b₄ * x (e 2)
    have Llive : atPoint L ≠ 0 := by
      simpa only [L, z, Function.comp_apply, map_add, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, z₁, mul_zero, zero_add] using mul_ne_zero bnz ztwo
    have inP : x (e 0) * x (e 3) * L ∈ P := by
      have hm : x (e 0) * x (e 3) * L ∈ Ideal.span {x (e 4)} := factor x linear cubic
      exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((inPrime _).mpr xzero))) hm
    have notZero (t : A) (nz : atPoint t ≠ 0) : f t ≠ 0 :=
      fun h => nz (inc ((inPrime _).mpr h))
    have van := (inPrime _).mp inP
    rw [map_mul, map_mul] at van
    have x₀ := (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_right (notZero L Llive))).resolve_right
      (notZero _ zthree)
    exact onLine 4 (by decide) xzero x₀
  · obtain ⟨q, y, yp, yvalues⟩ := cubicRightRatiosInDvr D R
    by_cases yzero : y (e 4) ∈ m
    · obtain ⟨k, before, _, _, support⟩ := cubicCommonRightZeroForcesLine D full.1 mixed six e known
        x generates c live linear p xp a g (IsFractionRing.injective _ _) ratios q y yp yvalues notMax 4 yzero
      exact onLine k before ((residue_eq_zero_iff _).mpr ((support _).mpr (Or.inl rfl)))
        ((residue_eq_zero_iff _).mpr ((support _).mpr (Or.inr rfl)))
    · have xunit : IsUnit (w (e 4)) := notMem_maximalIdeal.mp ((residue_eq_zero_iff _).not.mp xzero)
      have den : IsUnit (w (e 4) ^ 2 * y (e 4)) := (xunit.pow 2).mul (notMem_maximalIdeal.mp yzero)
      obtain ⟨t, ht, _⟩ := cubicTimeRatioOfDvd D full.2.2.2 p q g (IsFractionRing.injective _ _) w y
        ratios yvalues (e 0) (e 4) den.dvd
      exact ⟨t, ht⟩

end
end SquareFreeQuintic
