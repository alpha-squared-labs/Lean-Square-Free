/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricFixedRightDegree
public import SquareFreeQuintic.Geometry.Projections.PairedRightSectionDegree
import Mathlib.Tactic

/-! The fixed and moving contributions to the mixed degree of a quadric branch. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 1000000 in
open Classical in
/-- The same generic time member gives both terms of the time-cycle
decomposition and the extra (2c) in each retained triple's right section. -/
theorem branchTimeDegreesWithRightBound (D : Branch K) (full : fullProjections D 2)
    (oneZero : branchSectionAtMostOneLeftZero D) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
      (let J := branchTimeSectionIdeal D z
       let w (p : PrimeSpectrum (BiPoly 5)) :=
         (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
       let fixed := ∑ p ∈ coneMinimalComponents J with branchTimeBase D ≤ p.asIdeal, w p
       let moving := ∑ p ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ p.asIdeal, w p
       fixed = 5*c ∧ 5*c+moving = 4+d 1 ∧ moving = 4+d 1-5*c) ∧
      ∀ (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3}, sectionEquation D I P l s →
        finrank (pairedField D I) K*(l+2*s)+2*c ≤ d 1 := by
  obtain ⟨bad,c,finite,time⟩ := branchTimeFixedAndMovingDegrees D full oneZero mixed endPoint
  obtain ⟨other,c',finite',right⟩ := branchRightSectionFixedContribution D full oneZero mixed endPoint
  refine ⟨bad∪other,c,finite.union finite',fun z hz => ?_⟩
  obtain ⟨t,cycle⟩ := time z (fun h => hz (Or.inl h))
  obtain ⟨u,fixed⟩ := right z (fun h => hz (Or.inr h))
  have cEq : c = c' := (t 0).symm.trans (u 0)
  refine ⟨t,cycle,fun I l s P row => ?_⟩
  obtain ⟨g,gg,live,inBase,moving⟩ := pairedRightSectionOffBaseDegree D full mixed I row
  have paid := fixed I g gg live inBase
  rw [cEq]
  have total := (Nat.add_le_add_left moving (2*c')).trans paid
  simpa only [Nat.add_comm] using total

open Classical in
theorem quadricTimeDegreesWithRightBound (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (endPoint : d 0 = 2) :
    ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧ ∀ z ∉ bad,
      (∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
      (let J := branchTimeSectionIdeal D z
       let w (p : PrimeSpectrum (BiPoly 5)) :=
         (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
       let fixed := ∑ p ∈ coneMinimalComponents J with branchTimeBase D ≤ p.asIdeal, w p
       let moving := ∑ p ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ p.asIdeal, w p
       fixed = 5*c ∧ 5*c+moving = 4+d 1 ∧ moving = 4+d 1-5*c) ∧
      ∀ (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3}, sectionEquation D I P l s →
        finrank (pairedField D I) K*(l+2*s)+2*c ≤ d 1 :=
  branchTimeDegreesWithRightBound D full (quadricSectionNoSecondLeftZero D full degree) mixed endPoint


open Classical in
/-- For the quadric branch, either the common fixed left degree
is zero or one, or the first numerical model already follows. -/
theorem quadricFixedDegreeAlternatives (D : Branch K) (full : fullProjections D 2)
    (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2) :
    d 0 = 2 ∧ 4 ≤ d 2 ∧
      ∃ (bad : Set ℂ) (c : ℕ), bad.Finite ∧
        (∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) ∧
        6+2*c ≤ d 1 ∧ (c ≤ 1 ∨ (10 ≤ d 1 ∧ 4 ≤ d 2)) := by
  obtain ⟨e,_⟩ := quadricLeftProjectionDegreeTwo D full mixed degree bir
  obtain ⟨I,l,s,P,hl,_,row,q,_⟩ := quadricLeftCentreFreeProjection D full mixed degree bir
  let k := finrank (pairedField D I) K
  let _ : FiniteDimensional (pairedField D I) K := pairedProjectionFinite D 2 I full.1 full.2.1
  have kPos : 0<k := Module.finrank_pos
  have kl : 2 ≤ k*l := by
    by_contra! small
    have one : k*l=1 := by have := Nat.mul_pos kPos hl; omega
    obtain ⟨ko,lo⟩ := (mul_eq_one_iff_of_one_le kPos hl).mp one
    have two : s=2 := by simpa [ko] using (show k*s=2 from q)
    exact excluded ⟨I,P,by simpa only [lo,two] using row,IntermediateField.finrank_eq_one_iff_eq_top.mp ko⟩
  have right : 2*(k*l) ≤ d 2 := (surfaceProjectionIntersectionBounds D I full mixed row).2.1
  obtain ⟨bad,c,finite,formula⟩ := quadricTimeDegreesWithRightBound D full degree mixed e
  obtain ⟨z,hz⟩ := finite.exists_notMem
  have bound : k*(l+2*s)+2*c ≤ d 1 := (formula z hz).2.2 I row
  rw [Nat.mul_add,Nat.mul_left_comm k 2 s,show k*s=2 from q] at bound
  have base : 6+2*c ≤ d 1 := by omega
  exact ⟨e,by omega,bad,c,finite,fun z' hz' => (formula z' hz').1,base,by omega⟩

end
end SquareFreeQuintic
