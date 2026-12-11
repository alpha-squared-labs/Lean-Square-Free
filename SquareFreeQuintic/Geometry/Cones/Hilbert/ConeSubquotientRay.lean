/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientRay
public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeSubquotientFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle

/-! The leading Hilbert term of any bihomogeneous ideal subquotient killed by the incidence ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Every subquotient killed by N has finite length after localization at a minimal prime of N. -/
theorem coneSubquotientFiniteAtMinimal {h : ℕ} (I J N : Ideal (BiPoly h)) (le : I≤J)
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (hj : J.IsHomogeneous (coneDegreeSpace h)) (ann : N*J≤I)
    (p : PrimeSpectrum (BiPoly h)) (minimal : p.asIdeal∈N.minimalPrimes) :
    coneLocalSubquotientLength I J p ≠ ⊤ := by
  classical
  obtain ⟨L,pr,_,lens⟩ := coneSubquotientPrimeFiltration I J N le hi hj ann
  rw [lens,minimalFactorCount L pr p minimal]
  exact ENat.natCast_ne_top _

/-- All subquotients killed by N can be summed over the same minimal primes of N,
with their own local lengths. The limits supplied on those primes are unshifted. -/
theorem coneSubquotientIntegralRayCycle {h : ℕ} (I J N : Ideal (BiPoly h)) (le : I≤J)
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    (hn : N.IsHomogeneous (coneDegreeSpace h)) (ann : N*J≤I) (A B : ℕ) (ha : 0<A) (hb : 0<B) (r : ℕ)
    (v : PrimeSpectrum (BiPoly h) → ℝ) (piece : ∀ p ∈ coneMinimalComponents N,
      Tendsto (fun n : ℕ => conePieceDimension p.asIdeal ((n:ℤ)*A,(n:ℤ)*B)/(n:ℝ)^r) atTop (𝓝 (v p)))
    (s : ℤ × ℤ) :
    Tendsto (fun n : ℕ => (conePieceDimension I (((n:ℤ)*A,(n:ℤ)*B)-s) -
      conePieceDimension J (((n:ℤ)*A,(n:ℤ)*B)-s))/(n:ℝ)^r) atTop
      (𝓝 (∑ p ∈ coneMinimalComponents N, ((coneLocalSubquotientLength I J p).toNat : ℝ)*v p)) := by
  classical
  obtain ⟨L,pr,dims,lens⟩ := coneSubquotientPrimeFiltration I J N le hi hj ann
  have mem (p : PrimeSpectrum (BiPoly h)) : p∈coneMinimalComponents N ↔ p.asIdeal∈N.minimalPrimes := by
    simp [coneMinimalComponents]
  let d (n : ℕ) : ℤ × ℤ := ((n:ℤ)*A,(n:ℤ)*B)
  let w (n : ℕ) : ℝ := ((n:ℝ)^r)⁻¹
  have shifted (p : PrimeSpectrum (BiPoly h)) (hp : p∈coneMinimalComponents N) (t : ℤ × ℤ) :
      Tendsto (fun n => w n*conePieceDimension p.asIdeal (d n-t)) atTop (𝓝 (v p)) := by
    simpa only [w,d,div_eq_inv_mul] using
      conePrimeRayShift p.isPrime (minimalHomogeneous hn ((mem p).mp hp)) A B ha hb r (v p) (piece p hp) t
  have out := factorListCycleLimit N hn L (fun t => conePieceDimension I t-conePieceDimension J t)
    (coneLocalSubquotientLength I J) pr dims (fun p hp => (lens p).trans (minimalFactorCount L pr p hp))
    _ mem d w (fun n => by dsimp [w]; positivity) v shifted s
  simpa only [d,w,div_eq_inv_mul] using out

end
end SquareFreeQuintic
