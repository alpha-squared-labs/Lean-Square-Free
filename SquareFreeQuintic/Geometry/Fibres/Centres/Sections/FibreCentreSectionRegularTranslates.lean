/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCut
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Simultaneous regular cuts on the intermediate ideals of a homogeneous prime filtration. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- Setting a homogeneous coordinate equal to one is regular on any
homogeneous quotient, including quotients supported in the excluded chart. -/
theorem fibreCentreChartCutRegular (I : Ideal A) (hom : ∀ f∈I,∀ j,homogeneousComponent j f∈I) (i : Fin r) :
    I.colon {X i-1}=I := by
  apply le_antisymm _ Ideal.le_colon
  intro p hp
  have mem := Submodule.mem_colon_singleton.mp hp
  change p*(X i-1)∈I at mem
  rw [mul_sub,mul_one] at mem
  have each (j : ℕ) : homogeneousComponent j p∈I := by
    induction j with
    | zero =>
      have eqn := hom _ mem 0
      simpa only [map_sub,(isHomogeneous_X ℂ i).homogeneousComponent_mul_right,ite_eq_right (by decide : ¬1≤0),zero_sub,
        Submodule.neg_mem_iff] using eqn
    | succ j ih =>
      have eqn := hom _ mem (j+1)
      rw [map_sub,(isHomogeneous_X ℂ i).homogeneousComponent_mul_right,ite_eq_left (by omega),Nat.add_sub_cancel] at eqn
      simpa only [sub_sub_cancel] using I.sub_mem (I.mul_mem_right (X i) ih) eqn
  rw [←sum_homogeneousComponent p]
  exact I.sum_mem fun j _ => each j

private theorem regularTranslate (I : Ideal A) (u : A) :
    ∀ᶠ a : ℂ in cofinite,I.colon {u-C a}=I := by
  let q := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨E,small,good⟩ := fibreCentreTranslateExceptions (q u)
  filter_upwards [small.compl_mem_cofinite] with a ha
  apply le_antisymm _ Ideal.le_colon
  intro p hp
  have hz : q p*q (u-C a)=0 := (map_mul q p _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hp))
  have reg : q (u-C a)∈nonZeroDivisors (A ⧸ I) := by
    rw [map_sub,show q (C a)=algebraMap ℂ _ a from q.commutes a]; exact (good a ha).1
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff reg).mp hz)

/-- In any prescribed pair of parallel directions, excluding finitely
many first intercepts, then finitely many second intercepts, makes both
cuts regular simultaneously after dehomogenization on a finite list. -/
theorem fibreCentreSectionRegularTranslates (W : List (Ideal A))
    (hom : ∀ J∈W,∀ g∈J,∀ n,homogeneousComponent n g∈J) (i : Fin r) (u v : A) :
    ∀ᶠ a : ℂ in cofinite,∀ᶠ b : ℂ in cofinite,∀ J∈W,fibreCentreCutsRegular J [X i-1,u-C a,v-C b] := by
  classical
  let J₀ (J : Ideal A) := J⊔Ideal.span {X i-1}
  have first := (eventually_all_finset W.toFinset).mpr fun J _ => regularTranslate (J₀ J) u
  filter_upwards [first] with a ha
  have second := (eventually_all_finset W.toFinset).mpr fun J _ => regularTranslate (J₀ J⊔Ideal.span {u-C a}) v
  filter_upwards [second] with b hb J hJ
  exact ⟨fibreCentreChartCutRegular J (hom J hJ) i,ha J (List.mem_toFinset.mpr hJ),hb J (List.mem_toFinset.mpr hJ),trivial⟩

end
end SquareFreeQuintic
