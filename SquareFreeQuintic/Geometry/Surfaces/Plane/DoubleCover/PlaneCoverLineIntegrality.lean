/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverLinePole
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import all SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneCoverCoordinateValuation
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic

/-! Integral root values at the coordinate line local rings. -/

@[expose] public section
namespace SquareFreeQuintic

open IsLocalRing

private theorem valuationAtDvrOfNonintegral {S E K : Type*}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field E] [Field K]
    [Algebra S E] [IsFractionRing S E] [Algebra E K] [Algebra S K] [IsScalarTower S E K]
    [Algebra.IsAlgebraic E K] (t : S) (uniformizer : Irreducible t) (y : K)
    (notIntegral : ¬ IsIntegral S y) :
    ∃ V : ValuationSubring K, (∀ x : S, algebraMap S K x ∈ V) ∧
      algebraMap S K t ∈ V.nonunits ∧ y ∉ V := by
  let T := (integralClosure S K).toSubring
  have outside : y ∉ T := notIntegral
  obtain ⟨V,large,excluded⟩ := T.exists_le_valuationSubring_of_isIntegrallyClosedIn outside
  have small (s : S) : algebraMap S K s ∈ V := large ((integralClosure S K).algebraMap_mem s)
  refine ⟨V,small,?_,excluded⟩
  by_contra no
  have invT : (algebraMap S K t)⁻¹ ∈ V := by
    by_contra inverse
    exact no (V.mem_nonunits_iff_or.mpr (Or.inr inverse))
  have invS (s : S) (nonzero : s ≠ 0) : (algebraMap S K s)⁻¹ ∈ V := by
    obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nonzero uniformizer
    have invU : (algebraMap S K (u:S))⁻¹ = algebraMap S K (↑u⁻¹ : S) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [←map_mul,u.mul_inv,map_one]
    rw [map_mul,map_pow,mul_inv_rev,←inv_pow,invU]
    exact V.mul_mem _ _ (V.pow_mem invT n) (small _)
  have all (e : E) : algebraMap E K e ∈ V := by
    obtain ⟨x,s,hs,rfl⟩ := IsFractionRing.div_surjective S e
    rw [map_div₀,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply,div_eq_mul_inv]
    exact V.mul_mem _ _ (small x) (invS s (mem_nonZeroDivisors_iff_ne_zero.mp hs))
  let f : E →+* V := (algebraMap E K).codRestrict V.toSubring all
  let _ : Algebra E V := f.toAlgebra
  let _ : IsScalarTower E V K := IsScalarTower.of_algebraMap_eq' rfl
  have integral : IsIntegral E y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  exact excluded ((Subring.isIntegrallyClosedIn_iff (S := V)).mp inferInstance integral.tower_top)

/-- If the coordinate contributes zero to the time cycle, the normalized
root value is integral over the DVR of that coordinate line. -/
theorem planeTimeCoordinateIntegralDvr {S E K : Type}
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field E] [Field K]
    [Algebra ℂ S] [Algebra ℂ K] [Algebra S E] [IsFractionRing S E] [Algebra E K]
    [Algebra S K] [IsScalarTower S E K] [IsScalarTower ℂ S K] [Algebra.IsAlgebraic E K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (p i j : Fin 5) (x : Fin 5 → S) (coordinates : ∀ k, algebraMap S K (x k) = D.a k/D.a p)
    (uniformizer : Irreducible (x i)) (other : ∀ k, k ≠ i → IsUnit (x k))
    (vary : ∀ c : ℂ, x j-algebraMap ℂ S c ∉ maximalIdeal S)
    (z : ℂ) (zero : branchTimeCoordinateLeft D z i = 0) :
    IsIntegral S ((D.n-algebraMap ℂ K (D.θ i))/(D.a i/D.a p)^2) := by
  by_contra bad
  obtain ⟨V,small,nonunit,pole⟩ := valuationAtDvrOfNonintegral (E := E) (x i) uniformizer _ bad
  let f : S →+* V := (algebraMap S K).codRestrict V.toSubring small
  have constants (c : ℂ) : algebraMap ℂ K c ∈ V := by
    rw [IsScalarTower.algebraMap_apply ℂ S K]
    exact small _
  have value (k : Fin 5) : D.a k/D.a p ∈ V := coordinates k ▸ small (x k)
  have centre : D.a i/D.a p ∈ V.nonunits := coordinates i ▸ nonunit
  have inverse (k : Fin 5) (ne : k ≠ i) : (D.a k/D.a p)⁻¹ ∈ V := by
    obtain ⟨u,hu⟩ := other k ne
    have invU : (algebraMap S K (x k))⁻¹ = algebraMap S K (↑u⁻¹ : S) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      rw [←map_mul,←hu,u.mul_inv,map_one]
    rw [←coordinates k,invU]
    exact small _
  have varying (c : ℂ) : D.a j/D.a p-algebraMap ℂ K c ∉ V.nonunits := by
    rw [←coordinates j,IsScalarTower.algebraMap_apply ℂ S K,←map_sub]
    change (f (x j-algebraMap ℂ S c) : K) ∉ V.nonunits
    rw [V.coe_mem_nonunits_iff,notMem_maximalIdeal]
    exact ((notMem_maximalIdeal.mp (vary c))).map f
  have pos := planeTimeCoordinateLeftOfPole D full mixed V p i j constants value centre inverse varying pole z
  exact (Nat.ne_of_gt pos) zero

end SquareFreeQuintic
