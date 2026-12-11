/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionSubquotient
public import SquareFreeQuintic.Geometry.Cones.Sections.ConePairEuler
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreFilterRegularDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! Degree conservation for a proper two-hyperplane cut of an ordinary surface cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset
noncomputable section

private theorem selfSubquotientLength {R : Type*} [CommRing R] (I : Ideal R) (p : PrimeSpectrum R) :
    coneLocalSubquotientLength I I p = 0 := by
  let S := Localization.AtPrime p.asIdeal
  let W := I.map (algebraMap R S)
  change Module.length S (Submodule.map W.mkQ W) = 0
  rw [Submodule.mkQ_map_self]
  exact Module.length_eq_zero

theorem conePairLocalEulerOfFirstRegular {R : Type*} [CommRing R] (J : Ideal R) (g f : R)
    (reg : J.colon {g} = J) (p : PrimeSpectrum R) :
    let M := J ⊔ Ideal.span {g}
    conePairLocalEuler J g f p = ((coneLocalQuotientLength (M ⊔ Ideal.span {f}) p).toNat : ℤ) -
      (coneLocalSubquotientLength M (M.colon {f}) p).toNat := by
  intro M
  simp [M,conePairLocalEuler,reg,sup_eq_left.mpr (Ideal.mul_le_right : Ideal.span {f} * J ≤ J),
    inf_eq_right.mpr (Ideal.le_colon : J ≤ J.colon {f}),selfSubquotientLength]

variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- A proper pair of linear cuts has total local Euler degree equal to
the original cone degree. The second cut can have an annihilator. -/
theorem fibreCentrePairDegree (J : Ideal A)
    (hom : ∀ p ∈ J, ∀ j, homogeneousComponent j p ∈ J) {g f : A}
    (hg : g.IsHomogeneous 1) (hf : f.IsHomogeneous 1) (reg : J.colon {g} = J)
    (dim : affineDimension J = 3) :
    let M := J ⊔ Ideal.span {g}
    let N := M ⊔ Ideal.span {f}
    affineDimension N = 1 →
    ∃ T : Finset (PrimeSpectrum A),
      (∀ p, p ∈ T ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1) ∧
      (∀ p ∈ T, coneLocalQuotientLength N p ≠ ⊤ ∧ coneLocalSubquotientLength M (M.colon {f}) p ≠ ⊤) ∧
      affineDegree J = ∑ p ∈ T, (conePairLocalEuler J g f p : ℚ) * affineDegree p.asIdeal := by
  classical
  intro M N dimN
  let U := M.colon {f}
  have regular : fibreCentreFilterRegular J g :=
    ⟨0,fun _ _ p _ h => reg ▸ (show p ∈ J.colon {g} from Submodule.mem_colon_singleton.mpr h)⟩
  obtain ⟨dimM,degM⟩ := fibreCentreFilterRegularDegree J hom g hg regular (h := 2) (by decide) dim
  have hm := fibreCentreLinearCutHomogeneous J hom g hg
  have hn := fibreCentreLinearCutHomogeneous M hm f hf
  have hu (p : A) (hp : p ∈ U) (j : ℕ) : homogeneousComponent j p ∈ U := by
    have mem := hm (p*f) (Submodule.mem_colon_singleton.mp hp) (j+1)
    rw [hf.homogeneousComponent_mul_right,ite_eq_left (Nat.le_add_left 1 j),Nat.add_sub_cancel] at mem
    exact Submodule.mem_colon_singleton.mpr mem
  have ann : N * U ≤ M := by
    change (M ⊔ Ideal.span {f}) * U ≤ M
    rw [Ideal.sup_mul]
    exact sup_le Ideal.mul_le_left (Ideal.span_singleton_mul_le_iff.mpr fun a ha =>
      mul_comm a f ▸ Submodule.mem_colon_singleton.mp ha)
  obtain ⟨T,top,tn,budget⟩ := fibreCentreDegreeAssociativity N hn (h := 0) dimN
  obtain ⟨bound,tu,correction⟩ := fibreCentreSubquotientDegree M U N Ideal.le_colon hm hu ann dimN T top
  refine ⟨T,top,fun p hp => ⟨(tn p hp).2.2.1,tu p hp⟩,?_⟩
  let P := coordinateHilbert M
  let E := P - coordinateHilbert U
  have identity : Polynomial.taylor (-1) E = coordinateHilbert N - (P - Polynomial.taylor (-1) P) := by
    have eqn := congrArg (Polynomial.taylor (-1 : ℚ)) (fibreCentreHilbertColonPolynomial M hm hf)
    rw [map_add] at eqn
    simp only [Nat.cast_one,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero] at eqn
    change P = coordinateHilbert N + Polynomial.taylor (-1) (coordinateHilbert U) at eqn
    rw [show E = P - coordinateHilbert U from rfl,map_sub]
    linear_combination eqn
  have topEq := congrArg (fun F : Polynomial ℚ => F.coeff 1) identity
  have diff : (P - Polynomial.taylor (-1) P).coeff 1 = affineDegree M := by
    rw [hilbert_difference_coeff P 1 1 dimM.le,affineDegree,dimM]
    norm_num [P]
  rw [coeff_taylor_high E _ 1 bound] at topEq
  change E.coeff 1 = (coordinateHilbert N).coeff 1 - (P - Polynomial.taylor (-1) P).coeff 1 at topEq
  rw [diff] at topEq
  have degreeN : affineDegree N = (coordinateHilbert N).coeff 1 := by
    simp [affineDegree,dimN]
  have correction' : E.coeff 1 = ∑ p ∈ T, ((coneLocalSubquotientLength M U p).toNat : ℚ) * affineDegree p.asIdeal := by
    simpa only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul] using correction
  have eq : affineDegree J = affineDegree N - E.coeff 1 := by
    rw [←degM,degreeN]
    linarith
  rw [eq,budget,correction',←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [conePairLocalEulerOfFirstRegular J g f reg,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]

end
end SquareFreeQuintic
