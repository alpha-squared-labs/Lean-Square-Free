/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreSectionLimit
import Mathlib.Tactic

/-! Common projective section of the moving bases and the limit cycle,
and the remaining Chow restriction identities on that section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- The three plane parameters and their geometric properties on both
sides of specialization, referred to the original projective coordinates. -/
structure FibreCentreProperSection {ι κ : Type} (K : ι → Type)
    [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (excluded : Set ℂ) where
  c : ℂ
  b : Fin 3 → ℂ
  d : Fin 2 → ℂ
  point : c ∉ excluded
  transverse : o (i.succAbove (k.succAbove h)) ≠ ∑ v,d v*o (i.succAbove (k.succAbove (h.succAbove v)))
  sourceFinite : ∀ j, let J := RingHom.ker (fibreBoundaryBaseEvaluation (x j) i).toRingHom
                      Module.Finite ℂ (A₂ ⧸ J.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom)
  sourceInfinity : ∀ j,fibreCentreNoInfinity (x j) i k h d b
  limitFinite : ∀ a,Module.Finite ℂ (A₂ ⧸ (I a).map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom)
  limitInfinity : ∀ a,fibreCentreNoInfinity (genericPoint (I a)) i k h d b
  away : ∀ a, I a ≠ RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom →
    ¬(I a).map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom ≤ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)}

/-- A common proper transverse plane for countably many moving projected
surfaces and countably many limit cone components. The marked point
avoids any prescribed countable exceptional set on the line. -/
theorem fibreCentreChooseProperSection {ι κ : Type} [Countable ι] [Countable κ] (K : ι → Type)
    [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (unit : ∀ j a,x j a ≠ 0) (deg : ι → ℕ) (surf : ∀ j,projectedDegree (x j) 2 (deg j))
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (dim : ∀ a,affineDimension (I a)=3)
    (hom : ∀ a P, P∈I a → ∀ n,homogeneousComponent n P∈I a)
    (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : ∀ a (z : Fin 5 → ℂ), (∀ P∈I a,aeval z P=0) → ∀ t : ℂ, ∀ P∈I a,aeval (fun j => t*o j+z j) P=0)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (excluded : Set ℂ) (count : excluded.Countable) :
    Nonempty (FibreCentreProperSection K x I o i k h excluded) := by
  obtain ⟨c,hc,away⟩ := fibreCentreAvoidOtherCones o ou i k excluded count I dim hom cone
  let P (j : ι) (d : Fin 2 → ℂ) (b : Fin 3 → ℂ) :=
    let J := RingHom.ker (fibreBoundaryBaseEvaluation (x j) i).toRingHom
    Module.Finite ℂ (A₂ ⧸ J.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom) ∧
    fibreCentreNoInfinity (x j) i k h d b
  let Q (a : κ) (d : Fin 2 → ℂ) (b : Fin 3 → ℂ) :=
    Module.Finite ℂ (A₂ ⧸ (I a).map (fibreCentreProjectiveSection i k h (fibreCentreAffineCut c b) d).toRingHom) ∧
    fibreCentreNoInfinity (genericPoint (I a)) i k h d b
  have opens : ∀ a : ι ⊕ κ,fibreCentreSlopeOpens ((Sum.elim P Q) a) := by
    rintro (j|a)
    · apply fibreCentreProjectiveProper (x j) (unit j) _ i k h c
      exact fibreCentreBaseChartDimension (x j) (surf j)
    · exact fibreCentreConeProper (I a) (dim a) (hom a) (fibreCentreConeCoordinates (I a) (hom a) o ou (cone a)) i k h c
  obtain ⟨d,b,tr,all⟩ := fibreCentreCommonSlopes _ opens (fun a => o (i.succAbove (k.succAbove a))) h (ou _)
  exact ⟨⟨c,b,d,hc,tr,fun j => (all (.inl j)).1,fun j => (all (.inl j)).2,
    fun a => (all (.inr a)).1,fun a => (all (.inr a)).2,fun a ne => away a ne h b d⟩⟩

/-- On the chosen plane the two projective restriction identities and
the eventual pivot weight suffice to construct the slice data. The finite
algebras, isolation and transversality are supplied by the construction. -/
theorem fibreCentreProperSectionNorms {κ : Type} [Fintype κ] (planes : Finset κ) (weight : κ → ℕ)
    (K : ℕ → Type) [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (o : Fin 5 → ℂ) (i : Fin 5) (k : Fin 4) (h : Fin 3)
    (excluded : Set ℂ) (L : FibreCentreProperSection K x I o i k h excluded)
    (component : ∀ a,a∈planes ↔ I a=RingHom.ker (fibreCentrePlaneParam o i (i.succAbove k)).toRingHom)
    (m q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q) :
    let B := fibreCentreAffineCut L.c L.b
    let H := fibreCentrePlaneChart k h B (fibreCentreLinearNormal L.d)
    let G := fibreCentreProjectiveSection i k h B L.d
    let r := aeval (R := ℂ) (fibreCentreLineRestriction (fibreCentreSliceBasis i k h L.c L.b L.d))
    let S (n : ℕ) := (RingHom.ker (fibreBoundaryBaseEvaluation (x n) i).toRingHom).map H.toRingHom
    let T (a : κ) := (I a).map G.toRingHom
    (∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) i {a | a≠k} 1 m) →
    (∀ᶠ n in atTop, ∃ scale : ℂ, ∀ u, eval u (r (P n).val) = scale * Algebra.norm ℂ (Ideal.Quotient.mk (S n) (fibreCentreDualEquation u))) →
    (∃ scale : ℂ, scale≠0 ∧ ∀ u, eval u (r Q.val) = scale *
      ∏ a, (Algebra.norm ℂ (Ideal.Quotient.mk (T a) (fibreCentreDualEquation u)))^(weight a)) →
    Nonempty (FibreCentreSliceData q m P Q (∑ a∈planes, weight a)) := by
  intro B H G r S T sm source limit
  apply fibreCentreSliceOfNorms planes weight o i k h L.c L.b L.d L.transverse K x m q P Q I
    (fun a => (component a).mp) _ L.limitFinite (fun a ha => L.away a (fun eqn => ha ((component a).mpr eqn))) limit
  filter_upwards [sm,source] with n hn eqn
  exact ⟨hn,L.sourceFinite n,eqn⟩

end
end SquareFreeQuintic
