/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeLinearHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Intersection.SurfaceSectionHilbert
import SquareFreeQuintic.Geometry.Cones.Hilbert.ConeSubquotientRay
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Tactic

/-! Left and right degrees of the actual components of a paired section. -/

@[expose] public section
namespace SquareFreeQuintic

open Filter Finset MvPolynomial
open scoped Topology
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {h : ℕ}

private theorem coneLinearHilbertBound {I : Ideal (BiPoly h)} {l r : ℕ}
    (hilbert : coneLinearHilbert I l r) :
    ∃ M D : ℕ, ∀ n : ℕ, M<n → conePieceDimension I (n,n) ≤ (D:ℝ)*n+D := by
  obtain ⟨M,C,h⟩ := hilbert
  obtain ⟨D,hd⟩ := exists_nat_gt (max ((l:ℝ)+r) C)
  refine ⟨M.natAbs,D,fun n hn => ?_⟩
  have large : M < (n:ℤ) := by omega
  rw [h _ _ large large]
  push_cast
  have first := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hd.le) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [first,(le_max_right ((l:ℝ)+r) C).trans hd.le]

/-- A closed subscheme of a section has its linear coefficients computed on
the same minimal primes, using its own local quotient lengths. This keeps
embedded and contracted components out of the left-degree sum. -/
theorem coneLinearHilbertSectionQuotient {I J : Ideal (BiPoly h)} (le : I ≤ J)
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (hj : J.IsHomogeneous (coneDegreeSpace h))
    {l r : ℕ} (linear : coneLinearHilbert I l r) :
    coneLinearDegrees J =
      (∑ p ∈ coneMinimalComponents I, (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1,
       ∑ p ∈ coneMinimalComponents I, (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).2) := by
  obtain ⟨M,D,bound⟩ := coneLinearHilbertBound linear
  have JLinear := coneLinearHilbertOfBound J hj M D (fun n hn =>
    (dimensionAntitone le (n,n)).trans (bound n hn))
  have parts (p : PrimeSpectrum (BiPoly h)) (hp : p ∈ coneMinimalComponents I) :
      coneLinearHilbert p.asIdeal (coneLinearDegrees p.asIdeal).1 (coneLinearDegrees p.asIdeal).2 := by
    have min : p.asIdeal ∈ I.minimalPrimes := by simpa [coneMinimalComponents] using hp
    exact conePrimeLinearHilbertOfBound p.asIdeal (minimalHomogeneous hi min) M D (fun n hn =>
      (dimensionAntitone min.le (n,n)).trans (bound n hn))
  let T := coneMinimalComponents I
  let w (p : PrimeSpectrum (BiPoly h)) := (coneLocalQuotientLength J p).toNat
  let d (p : PrimeSpectrum (BiPoly h)) := coneLinearDegrees p.asIdeal
  let L := ∑ p ∈ T, w p*(d p).1
  let R := ∑ p ∈ T, w p*(d p).2
  have full (p : PrimeSpectrum (BiPoly h)) :
      coneLocalSubquotientLength J ⊤ p = coneLocalQuotientLength J p := by
    dsimp only [coneLocalSubquotientLength,coneLocalQuotientLength]
    rw [Ideal.map_top,(Submodule.map_mkQ_eq_top _ _).mpr (sup_top_eq _),Module.length_top]
  have zero (e : ℤ × ℤ) : conePieceDimension (⊤ : Ideal (BiPoly h)) e = 0 := by
    simp [conePieceDimension,Module.finrank_zero_of_subsingleton]
  have ray (A B : ℕ) (hA : 0<A) (hB : 0<B) :
      ((coneLinearDegrees J).1:ℝ)*A+((coneLinearDegrees J).2:ℝ)*B = (L:ℝ)*A+(R:ℝ)*B := by
    have sum := coneSubquotientIntegralRayCycle J ⊤ I le_top hj (Ideal.IsHomogeneous.top _) hi
      (show I*⊤ ≤ J by simpa using le) A B hA hB 1 (fun p => ((d p).1:ℝ)*A+((d p).2:ℝ)*B)
      (fun p hp => by simpa only [pow_one] using coneLinearHilbertRay (parts p hp) A B hA hB) 0
    simp only [sub_zero,pow_one,zero,full] at sum
    rw [tendsto_nhds_unique (coneLinearHilbertRay JLinear A B hA hB) sum]
    simp only [L,R,Nat.cast_sum,Nat.cast_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    change (w p:ℝ)*_ = _
    ring
  have x := ray 1 1 one_pos one_pos
  have y := ray 2 1 (by decide) one_pos
  norm_num at x y
  apply Prod.ext
  · exact_mod_cast (show ((coneLinearDegrees J).1:ℝ) = L by linarith)
  · exact_mod_cast (show ((coneLinearDegrees J).2:ℝ) = R by linarith)

private theorem coneLinearHilbertOfNat {I : Ideal (BiPoly h)} (l r : ℕ)
    (data : ∃ (M : ℕ) (C : ℝ), ∀ a b : ℕ, M<a → M<b →
      conePieceDimension I (a,b) = (l:ℝ)*a + (r:ℝ)*b + C) :
    coneLinearHilbert I l r := by
  obtain ⟨M,C,eq⟩ := data
  refine ⟨M,C,fun a b ha hb => ?_⟩
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg M).trans ha.le)
  obtain ⟨b,rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg M).trans hb.le)
  simpa only [Int.cast_natCast] using eq a b (by exact_mod_cast ha) (by exact_mod_cast hb)

/-- A nonzero section of bidegree `(u,v)` has the two actual left and right
linear coefficients, including all scheme multiplicities. -/
theorem branchSurfaceSectionLinearHilbert {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ K = 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (u v : ℕ) (f : BiPoly 5) (hom : f ∈ coneDegreeSpace 5 (u,v))
    (nonzero : coneScaleEval D.a D.b f ≠ 0) :
    coneLinearHilbert (RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f})
      (u*d 0+v*d 1) (u*d 1+v*d 2) := by
  apply coneLinearHilbertOfNat
  obtain ⟨M,C,poly⟩ := branchSurfaceSectionHilbert D dim mixed u v f hom nonzero
  exact ⟨M,C,fun a b ha hb => by push_cast; exact poly _ _ ha hb⟩

open Classical in
/-- A sufficiently large power of a homogeneous equation retains the
full left multiplicity of each section curve contained in that equation.
The equality computes the retained cycle on the original section. -/
theorem coneSectionLeftDegreeAlong {I : Ideal (BiPoly h)} {l r : ℕ}
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (linear : coneLinearHilbert I l r)
    (x : BiPoly h) {s : ℤ × ℤ} (hom : x ∈ coneDegreeSpace h s) :
    ∃ N : ℕ, ∀ n ≥ N,
      (coneLinearDegrees (I ⊔ Ideal.span {x^n})).1 =
        ∑ p ∈ coneMinimalComponents I with x ∈ p.asIdeal,
          (coneLocalQuotientLength I p).toNat*(coneLinearDegrees p.asIdeal).1 := by
  let T := coneMinimalComponents I
  let g (p : PrimeSpectrum (BiPoly h)) := algebraMap (BiPoly h) (Localization.AtPrime p.asIdeal)
  have localPower (p : PrimeSpectrum (BiPoly h)) :
      ∃ m : ℕ, p∈T → x∈p.asIdeal → (g p x)^m ∈ I.map (g p) := by
    by_cases h : p∈T ∧ x∈p.asIdeal
    · have min : p.asIdeal ∈ I.minimalPrimes := by simpa [T,coneMinimalComponents] using h.1
      have radical : (I.map (g p)).radical = p.asIdeal.map (g p) :=
        IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ _ _ min
      have inside : g p x ∈ (I.map (g p)).radical := radical ▸ Ideal.mem_map_of_mem (g p) h.2
      obtain ⟨m,hm⟩ := inside
      exact ⟨m,fun _ _ => hm⟩
    · exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩
  choose m hm using localPower
  refine ⟨T.sup m,fun n hn => ?_⟩
  let J := I ⊔ Ideal.span {x^n}
  have jh : J.IsHomogeneous (coneDegreeSpace h) :=
    hi.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_, hom.pow n⟩))
  have cycle := congrArg Prod.fst (coneLinearHilbertSectionQuotient le_sup_left hi jh linear)
  change (coneLinearDegrees J).1 = ∑ p ∈ T, (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1 at cycle
  rw [cycle, sum_filter]
  apply sum_congr rfl
  intro p hp
  have loc : J.map (g p) = I.map (g p) ⊔ Ideal.span {(g p x)^n} := by
    rw [show J=I ⊔ Ideal.span {x^n} from rfl,Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_pow]
  by_cases inside : x∈p.asIdeal
  · rw [ite_eq_left inside]
    have mm : m p ≤ n := (le_sup (f := m) hp).trans hn
    have mem : (g p x)^n ∈ I.map (g p) := by
      rw [←Nat.add_sub_of_le mm,pow_add]
      exact (I.map (g p)).mul_mem_right _ (hm p hp inside)
    have eq : J.map (g p) = I.map (g p) :=
      loc.trans (sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)))
    rw [coneLocalQuotientLength,coneLocalQuotientLength]
    change (Module.length _ (_ ⧸ J.map (g p))).toNat * _ = (Module.length _ (_ ⧸ I.map (g p))).toNat * _
    rw [eq]
  · rw [ite_eq_right inside]
    have unit : IsUnit (g p x) := IsLocalization.map_units _ (⟨x,inside⟩ : p.asIdeal.primeCompl)
    have eq : J.map (g p) = ⊤ := by rw [loc,Ideal.span_singleton_eq_top.mpr (unit.pow n),sup_top_eq]
    change (Module.length _ (_ ⧸ J.map (g p))).toNat * _ = 0
    rw [eq]
    simp [Module.length_eq_zero]

end
end SquareFreeQuintic
