/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import Mathlib.Tactic

/-! The linear coefficient after restricting a curve section to a principal open. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem coneColonPowersStabilize {h : ℕ} (J : Ideal (BiPoly h)) (u : BiPoly h) :
    ∃ n : ℕ, ∀ m ≥ n, J.colon {u^n} = J.colon {u^m} := by
  let C : ℕ →o Ideal (BiPoly h) :=
    { toFun := fun n => J.colon {u^n}
      monotone' := by
        intro n m nm x mem
        rw [Submodule.mem_colon_singleton,smul_eq_mul] at mem ⊢
        rw [←Nat.add_sub_of_le nm,pow_add,←mul_assoc]
        exact J.mul_mem_right _ mem }
  exact monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherianRing (BiPoly h)) C

/-- Once the colons stabilize, every element killed by some power is in the
colon by any sufficiently large power. -/
theorem coneColonPowersSaturated {h : ℕ} {J : Ideal (BiPoly h)} {u F : BiPoly h}
    {N n : ℕ} (stable : ∀ m ≥ N, J.colon {u^N} = J.colon {u^m}) (large : N ≤ n)
    (mem : ∃ j : ℕ, u^j*F ∈ J) : F ∈ J.colon {u^n} := by
  obtain ⟨j,hj⟩ := mem
  rw [←stable n large,stable (n+j) (by omega),Submodule.mem_colon_singleton,smul_eq_mul,
    pow_add,mul_comm F,mul_assoc]
  exact J.mul_mem_left _ hj

/-- The Hilbert function of a homogeneous principal colon of a curve
section is still eventually linear in the two degrees. -/
theorem coneLinearHilbertPrincipalColon {h : ℕ} {I : Ideal (BiPoly h)} {l r : ℕ}
    (hom : I.IsHomogeneous (coneDegreeSpace h)) (linear : coneLinearHilbert I l r)
    {s : ℤ × ℤ} {u : BiPoly h} (grade : u ∈ coneDegreeSpace h s) :
    let C := I.colon {u}
    coneLinearHilbert C (coneLinearDegrees C).1 (coneLinearDegrees C).2 := by
  obtain ⟨M,D,bound⟩ := coneLinearHilbertBound linear
  exact coneLinearHilbertOfBound _ (colonHomogeneous hom grade) M D
    (fun n hn => (dimensionAntitone Ideal.le_colon (n,n)).trans (bound n hn))

/-- The closed part and the principal colon account for the same two
linear coefficients of a section before restriction. -/
theorem coneLinearDegreesPrincipalCut {h : ℕ} {I : Ideal (BiPoly h)} {l r : ℕ}
    (hom : I.IsHomogeneous (coneDegreeSpace h)) (linear : coneLinearHilbert I l r)
    {s : ℤ × ℤ} {u : BiPoly h} (grade : u ∈ coneDegreeSpace h s) :
    let J := I ⊔ Ideal.span {u}
    let C := I.colon {u}
    coneLinearDegrees I =
      ((coneLinearDegrees J).1+(coneLinearDegrees C).1,
       (coneLinearDegrees J).2+(coneLinearDegrees C).2) := by
  intro J C
  have hJ : J.IsHomogeneous (coneDegreeSpace h) :=
    hom.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,grade⟩))
  obtain ⟨M,D,bound⟩ := coneLinearHilbertBound linear
  obtain ⟨m,a,eqJ⟩ := coneLinearHilbertOfBound J hJ M D
    (fun n hn => (dimensionAntitone le_sup_left (n,n)).trans (bound n hn))
  obtain ⟨n,b,eqC⟩ := coneLinearHilbertPrincipalColon hom linear grade
  let dJ := coneLinearDegrees J
  let dC := coneLinearDegrees C
  apply coneLinearDegreesOfHilbert
  have eqn : coneLinearHilbert I (dJ.1+dC.1) (dJ.2+dC.2) := by
    let N := max m (n+max s.1 s.2)
    refine ⟨N,a+b-(dC.1:ℝ)*s.1-(dC.2:ℝ)*s.2,fun x y hx hy => ?_⟩
    have uN : n+max s.1 s.2 ≤ N := le_max_right _ _
    have first : n < x-s.1 := by have e := le_max_left s.1 s.2; omega
    have second : n < y-s.2 := by have e := le_max_right s.1 s.2; omega
    have cut := conePieceColonCut I hom grade (x,y)
    change conePieceDimension I (x,y) = conePieceDimension J (x,y)+conePieceDimension C ((x,y)-s) at cut
    rw [cut,eqJ _ _ ((le_max_left _ _).trans_lt hx) ((le_max_left _ _).trans_lt hy),
      show (x,y)-s = (x-s.1,y-s.2) from rfl,eqC _ _ first second]
    push_cast
    ring
  exact eqn

open Classical in
/-- The left coefficient of the colon by a high power counts precisely
the section components meeting the principal open, with their original
generic lengths. -/
theorem coneSectionLeftDegreeOnOpen {h : ℕ} {J : Ideal (BiPoly h)} {l r : ℕ}
    (hom : J.IsHomogeneous (coneDegreeSpace h)) (linear : coneLinearHilbert J l r)
    (u : BiPoly h) {s : ℤ × ℤ} (grade : u ∈ coneDegreeSpace h s) :
    ∃ N : ℕ, ∀ n ≥ N, (coneLinearDegrees (J.colon {u^n})).1 =
      ∑ p ∈ coneMinimalComponents J with u ∉ p.asIdeal,
        (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1 := by
  obtain ⟨N,closed⟩ := coneSectionLeftDegreeAlong hom linear u grade
  refine ⟨N,fun n hn => ?_⟩
  have cut := congrArg Prod.fst (coneLinearDegreesPrincipalCut hom linear (grade.pow n))
  have full := congrArg Prod.fst (coneLinearHilbertSectionQuotient le_rfl hom hom linear)
  let w (p : PrimeSpectrum (BiPoly h)) :=
    (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1
  change (coneLinearDegrees J).1 =
    (coneLinearDegrees (J ⊔ Ideal.span {u^n})).1+(coneLinearDegrees (J.colon {u^n})).1 at cut
  change (coneLinearDegrees J).1 = ∑ p ∈ coneMinimalComponents J, w p at full
  have split := sum_filter_add_sum_filter_not (coneMinimalComponents J) (fun p => u ∈ p.asIdeal) w
  rw [closed n hn,full,←split] at cut
  exact Nat.add_left_cancel cut.symm

/-- Projecting and padding a family of section spaces by fixed degrees
preserves a lower bound for its coefficient of the left degree. -/
theorem coneLinearHilbertLeftLe {h m : ℕ} {I : Ideal (BiPoly h)} {J : Ideal (BiPoly m)}
    {l r l' r' : ℕ} (one : coneLinearHilbert I l r) (two : coneLinearHilbert J l' r')
    (k n : ℕ) (bound : ∀ a b : ℕ, (k:ℝ)*conePieceDimension I (a,b) ≤
      conePieceDimension J ((a+n : ℕ),(b+n : ℕ))) : k*l ≤ l' := by
  obtain ⟨M,C,left⟩ := one
  obtain ⟨N,D,right⟩ := two
  by_contra! small
  have gap : 0 < (k:ℝ)*l-l' := by
    exact sub_pos.mpr (by exact_mod_cast small)
  let b := M.natAbs + N.natAbs + 1
  let excess := (l':ℝ)*n+r'*((b:ℝ)+n)+D-k*(r*b+C)
  obtain ⟨t,ht⟩ := exists_nat_gt (excess/((k:ℝ)*l-l'))
  let a := b+t
  have bounds := bound a b
  rw [left _ _ (by dsimp [a,b]; omega) (by dsimp [b]; omega),
      right _ _ (by dsimp [a,b]; omega) (by dsimp [b]; omega)] at bounds
  push_cast at bounds
  have spread := ((div_lt_iff₀ gap).mp ht).trans_le
    (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ a by exact_mod_cast (by dsimp [a]; omega : t ≤ a)) gap.le)
  dsimp [excess] at spread
  nlinarith only [bounds,spread]

end
end SquareFreeQuintic
