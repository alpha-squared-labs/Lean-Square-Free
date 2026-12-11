/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! Restriction of the primitive pencil to the actual coordinate sections. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

/-- On the coordinate section (a_i=0), every other coordinate square
divides the restriction of the denominator. -/
theorem quadricRestrictedDenominator (θ : V) (distinct : Function.Injective θ)
    (a : Fin 5 → A) (N L : A) (square : ∀ i, (a i)^2 ∣ N-C (θ i)*L)
    (i j : Fin 5) (apart : i ≠ j) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {a i})
    (q (a j))^2 ∣ q L := by
  intro q
  have member : q (N-C (θ i)*L) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (square i)))
  have numerator : q N = q (C (θ i))*q L := by
    rw [map_sub,map_mul] at member
    exact sub_eq_zero.mp member
  have root : q (N-C (θ j)*L) = q (C (θ i-θ j))*q L := by
    rw [map_sub,map_mul,numerator,← sub_mul,← map_sub,← map_sub]
  have unit : IsUnit (q (C (θ i-θ j))) :=
    ((IsUnit.mk0 _ (sub_ne_zero.mpr (distinct.ne apart))).map C).map q
  have divides := map_dvd q (square j)
  rw [map_pow,root] at divides
  exact unit.dvd_mul_left.mp divides

set_option maxHeartbeats 1000000 in
/-- The other coordinate sections have pairwise comaximal restrictions
when the chosen section has no triple coordinate point. -/
theorem quadricRestrictedCoordinatesCoprime (a : Fin 5 → A) (i : Fin 5)
    (noTriple : ∀ j k, i ≠ j → i ≠ k → j ≠ k → ∀ x : Fin 2 → ℂ,
      aeval x (a i) = 0 → aeval x (a j) = 0 → aeval x (a k) ≠ 0)
    (j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {a i})
    IsCoprime (q (a j)) (q (a k)) := by
  intro q
  let J : Ideal A := Ideal.span {a i,a j,a k}
  have noPoint : zeroLocus ℂ J = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact noTriple j k ij ik jk x (hx _ (Ideal.subset_span (by simp)))
      (hx _ (Ideal.subset_span (by simp))) (hx _ (Ideal.subset_span (by simp)))
  have top : J = ⊤ := by
    apply Ideal.radical_eq_top.mp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),noPoint,vanishingIdeal_empty]
  have mapped := congrArg (Ideal.map q.toRingHom) top
  have q0 : q.toRingHom (a i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have join : Ideal.span {q (a j)} ⊔ Ideal.span {q (a k)} = ⊤ := by
    simp only [J,Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Set.image_singleton,q0,
      Ideal.span_singleton_zero,bot_sup_eq,Ideal.map_top] at mapped
    exact mapped
  exact (Ideal.isCoprime_span_singleton_iff ..).mp (Ideal.isCoprime_iff_sup_eq.mpr join)

/-- In the absence of triple coordinate points, the four squares on a
single coordinate section divide its denominator as a product. -/
theorem quadricRestrictedDenominatorProduct (θ : V) (distinct : Function.Injective θ)
    (a : Fin 5 → A) (N L : A) (square : ∀ i, (a i)^2 ∣ N-C (θ i)*L)
    (i : Fin 5)
    (noTriple : ∀ j k, i ≠ j → i ≠ k → j ≠ k → ∀ x : Fin 2 → ℂ,
      aeval x (a i) = 0 → aeval x (a j) = 0 → aeval x (a k) ≠ 0) :
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {a i})
    (∏ j ∈ univ.erase i,(q (a j))^2) ∣ q L := by
  classical
  intro q
  apply Finset.prod_dvd_of_coprime
  · intro j hj k hk jk
    have coprime := quadricRestrictedCoordinatesCoprime a i noTriple j k
      (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm jk
    exact coprime.pow_left.pow_right
  · intro j hj
    exact quadricRestrictedDenominator θ distinct a N L square i j (mem_erase.mp hj).1.symm

set_option maxHeartbeats 1300000 in
/-- Every triple of zeros of the affine coordinate polynomials would give
an occupied triple projection centre on the original quadric. -/
theorem quadricChartNoTripleZero {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (cnz : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F ∣ G)
    (E : W ≃ₗ[ℂ] W) (model : ∀ x, quadricChartForm h (E x) = aeval x F)
    (noCentre : ∀ i j, i ≠ j → ¬ fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j))
    (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : Fin 2 → ℂ)
    (hi : aeval x (quadricChartCoordinate h e c E i) = 0)
    (hj : aeval x (quadricChartCoordinate h e c E j) = 0) :
    aeval x (quadricChartCoordinate h e c E k) ≠ 0 := by
  intro hk
  let U := cubicCommonPlaneCoordinates e
  let y := quadricChartPoint h x
  let v := cubicCommonSpaceLift e c (E.symm y)
  have proj : v ∘ U = E.symm y := cubicCommonSpaceLiftProjection e c _
  have nz : v ≠ 0 := by
    intro dead
    have b : E.symm y = 0 := by rw [←proj,dead]; rfl
    have atY := congrArg E b
    rw [E.apply_symm_apply,map_zero] at atY
    exact one_ne_zero (congrFun atY 3)
  have lifted : ∑ l,algebraMap ℂ ℂ (c l)*v l = 0 := cubicCommonSpaceLiftRelation e c (cnz (e 3)) _
  have rel : ∑ l,c l*v l = 0 := by
    calc
      _ = ∑ l,algebraMap ℂ ℂ (c l)*v l := sum_congr rfl (fun l _ =>
        congrArg (· * v l) (Algebra.algebraMap_self_apply (c l)).symm)
      _ = 0 := lifted
  have fzero : aeval (v ∘ U) F = 0 := by
    rw [proj,← model,E.apply_symm_apply,quadricChartForm_apply]
    fin_cases h <;> simp [y,quadricChartPoint]
  have on : fibreCentreOnProjectedSurface D.a v :=
    (surfaceThreeSpaceChartEquation D e c (cnz _) relation F hom kernel v lifted).mpr fzero
  have pairs : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      ∃ m n : Fin 5, m ≠ n ∧ ∀ l, l ≠ m → l ≠ n → l=i ∨ l=j ∨ l=k := by decide
  obtain ⟨m,n,mn,rest⟩ := pairs i j k ij ik jk
  have support (l : Fin 5) (lm : l ≠ m) (ln : l ≠ n) : v l = 0 := by
    rcases rest l lm ln with hi' | hj' | hk'
    · rw [hi']
      exact (quadricChartCoordinateValue h e c E i x).symm.trans hi
    · rw [hj']
      exact (quadricChartCoordinateValue h e c E j x).symm.trans hj
    · rw [hk']
      exact (quadricChartCoordinateValue h e c E k x).symm.trans hk
  have scale := quadricLeftCentreUnique c cnz m n mn v rel support
  have snz : c m*v m ≠ 0 := fun z => nz (by rw [scale,z,zero_smul])
  exact noCentre m n mn ((leftOnScaleIff snz).mp (scale ▸ on))

/-- The product of the four restricted squares divides the denominator on
every actual coordinate section when the quadric has no occupied centre. -/
theorem quadricChartRestrictedDenominatorProduct {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (h : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (cnz : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F ∣ G)
    (E : W ≃ₗ[ℂ] W) (model : ∀ x, quadricChartForm h (E x) = aeval x F)
    (noCentre : ∀ i j, i ≠ j → ¬ fibreCentreOnProjectedSurface D.a (quadricLeftCentre c i j))
    (N L : A) (square : ∀ i, (quadricChartCoordinate h e c E i)^2 ∣ N-C (D.θ i)*L)
    (i : Fin 5) :
    let a := quadricChartCoordinate h e c E
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {a i})
    (∏ j ∈ univ.erase i,(q (a j))^2) ∣ q L :=
  quadricRestrictedDenominatorProduct D.θ D.distinct _ N L square i
    (fun j k ij ik jk x hi hj => quadricChartNoTripleZero D h e c cnz relation F hom kernel E model
      noCentre i j k ij ik jk x hi hj)

end
end SquareFreeQuintic
