/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreFullDegreeSection
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreTranslatedChart
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCutColon
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionAssociativity
import Mathlib.Tactic

/-! A single pair of hyperplanes for full degrees and the local multiplicities of the limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin (r+1)) ℂ

private theorem chartDisjoint {R : Type} [CommRing R] (S : Ideal R) (t : R) {n : ℕ}
    (power : t^n∈S) : S⊔Ideal.span {t-1}=⊤ := by
  by_contra ne
  obtain ⟨M,maximal,inc⟩ := Ideal.exists_le_maximal _ ne
  have ht := maximal.isPrime.mem_of_pow_mem n (inc (Ideal.mem_sup_left power))
  have hd : t-1∈M := inc (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  exact maximal.ne_top (M.eq_top_iff_one.mpr (sub_sub_cancel t 1 ▸ M.sub_mem ht hd))

private theorem emptyChart {R : Type} [CommRing R] (P : Ideal R) (t x y : R) {n : ℕ}
    (power : t^n∈fibreCentreCutIdeal P [x,y]) : fibreCentreCutIdeal P [t-1,x,y]=⊤ := by
  rw [cutCons P (t-1) [x,y], fibreCentreCutIdealSup]
  exact chartDisjoint (fibreCentreCutIdeal P [x,y]) t power

/-- For any countable family of surface cones whose top components meet
the chart, the same two cuts realize every affine degree and the local
multiplicity formula for a specified limit ideal. Both cuts can also
be required to belong to prescribed successive nonempty polynomial opens. -/
theorem fibreCentreCommonSectionCycle {ι : Type} [Countable ι]
    (I : ι → Ideal A) (hom : ∀ j f,f∈I j → ∀ n,homogeneousComponent n f∈I j)
    (dim : ∀ j,affineDimension (I j)=3) (e : ι → ℕ) (deg : ∀ j,affineDegree (I j)=(e j:ℚ))
    (i : Fin (r+1)) (live : ∀ j (p : PrimeSpectrum A),I j≤p.asIdeal → affineDimension p.asIdeal=3 → X i∉p.asIdeal)
    (J : Ideal A) (graded : ∀ f∈J,∀ n,homogeneousComponent n f∈J) (dJ : affineDimension J=3)
    (T : Finset (PrimeSpectrum A)) (top : ∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3)
    (D : A) (nz : D≠0) (E : (Fin (r+1) → ℂ) → A) (openE : ∀ z,eval z D≠0 → E z≠0) :
    ∃ z t,let x := fibreCentreLinearEquation z; let y := fibreCentreLinearEquation t
      eval z D≠0 ∧ eval t (E z)≠0 ∧ (∀ j,fibreCentreSectionHasDegree (I j) i x y (e j) ∧ fibreCentreCutsRegular (I j⊔Ideal.span {X i-1}) [x,y]) ∧
      ∀ q,let cuts := [X i-1,x,y]
        coneLocalQuotientLength (fibreCentreCutIdeal J cuts) q=∑ p∈T,
          (coneLocalQuotientLength J p).toNat • coneLocalQuotientLength (fibreCentreCutIdeal p.asIdeal cuts) q := by
  classical
  obtain ⟨L,W,pr,_,gradedW,localSum⟩ := fibreCentreSectionPrimeFactors J graded
  let low := L.toFinset \ T
  have inL (p : low) := List.mem_toFinset.mp (mem_sdiff.mp p.property).1
  let C : (ι ⊕ ι ⊕ low) → Ideal A := Sum.elim I (Sum.elim (fun j => I j⊔Ideal.span {X i}) (fun p => p.val.asIdeal))
  have homC (j) : ∀ f∈C j,∀ n,homogeneousComponent n f∈C j := by
    rcases j with j|j
    · exact hom j
    rcases j with j|p
    · exact fibreCentreLinearCutHomogeneous (I j) (hom j) _ (isHomogeneous_X ..)
    · exact (pr p.val (inL p)).2
  let U : ι ⊕ W.toFinset → Ideal A := Sum.elim I Subtype.val
  let B (k) := U k⊔Ideal.span {X i-1}
  obtain ⟨z,t,hz,ht,rf,ra⟩ := fibreCentreCommonHyperplanes C homC B i
    (fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) D nz E openE
  let x := fibreCentreLinearEquation z
  let y := fibreCentreLinearEquation t
  let cuts := [X i-1,x,y]
  refine ⟨z,t,hz,ht,fun j => ⟨fibreCentreFullDegreeSection (I j) (hom j) (dim j) (e j) (deg j) i (live j) x y
    (fibreCentreLinearEquationHom z) (fibreCentreLinearEquationHom t) (rf (.inl j)) (rf (.inr (.inl j))),ra (.inl j)⟩,?_⟩
  intro q
  have regs (K) (mem : K∈W) : fibreCentreCutsRegular K cuts :=
    ⟨fibreCentreChartCutRegular K (gradedW K mem) i,ra (.inr ⟨K,List.mem_toFinset.mpr mem⟩)⟩
  change coneLocalQuotientLength (fibreCentreCutIdeal J cuts) q=_
  rw [localSum cuts regs q]
  apply sectionSumTop J dJ T top L (fun p hp => (pr p hp).1) (localSum [] (fun _ _ => trivial))
  intro p hp out
  let k : low := ⟨p,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hp,out⟩⟩
  have bd := (fibreCentreQuotientDimension (pr p hp).1).trans dJ.le
  have small : affineDimension p.asIdeal<3 := lt_of_le_of_ne bd (fun eqn => out ((top p).mpr ⟨(pr p hp).1,eqn⟩))
  obtain ⟨n,_,power⟩ := fibreCentreLowerConeCut p.asIdeal (pr p hp).2 (Nat.le_of_lt_succ small) x y
    (fibreCentreLinearEquationHom z) (fibreCentreLinearEquationHom t) (rf (.inr (.inr k))).1 (rf (.inr (.inr k))).2
  have dead : fibreCentreCutIdeal p.asIdeal cuts=⊤ := emptyChart p.asIdeal (X i) x y (power i)
  rw [dead]; simp [coneLocalQuotientLength,Ideal.map_top,Module.length_eq_zero]

end
end SquareFreeQuintic
