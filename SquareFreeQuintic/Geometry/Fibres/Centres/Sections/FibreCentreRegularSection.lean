/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCut
import all SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreCommonPlane
import Mathlib.Tactic

/-! A common proper section cut by two successive non-zero-divisors on
all the moving surfaces and all the limit components. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private def parallelCuts (J : Ideal A₄) (k : Fin 4) (h : Fin 3) (d : Fin 2 → ℂ) (b : Fin 3 → ℂ) (c : ℂ) :=
  fibreCentreRegularCuts J k h c b d ∧
  Module.Finite ℂ (A₂ ⧸ J.map (fibreCentrePlaneChart k h (fibreCentreAffineCut c b) (fibreCentreLinearNormal d)).toRingHom)

private theorem parallelOpens {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (unit : ∀ j,x j ≠ 0)
    (dim : ∀ r, Algebra.trdeg ℂ (A₄ ⧸ RingHom.ker (fibreBoundaryBaseEvaluation x r).toRingHom) ≤ 2)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) :
    let J := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
    fibreCentreSlopeOpens fun d b => fibreCentreNoInfinity x i k h d b ∧
      ∃ E : Set ℂ,E.Finite ∧ ∀ c∉E,parallelCuts J k h d b c := by
  intro J
  have : J.IsPrime := RingHom.ker_isPrime _
  let N (v : Fin 3) := Ideal.Quotient.mk J (X (k.succAbove v))
  have nz : N h ≠ 0 := by
    simpa only [Fin.insertNth_apply_succAbove] using coordinateLive x unit i (i.succAbove (k.succAbove h))
  obtain ⟨A,nA,first⟩ := fibreCentreSlopePolynomial (N h) (fun v => N (h.succAbove v)) (Or.inl nz)
  obtain ⟨D,nD,f⟩ := fibreCentreProjectiveProper x unit dim i k h 0
  refine ⟨A*D,mul_ne_zero nA nD,fun d hd => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hd
  obtain ⟨B,nB,g⟩ := f d hd.2
  exact ⟨B,nB,fun b hb => ⟨(g b hb).2,fibreCentreRegularTranslates J (dim i) k h b d (first d hd.1)⟩⟩

/-- The common plane can be chosen so that both equations are successive
non-zero-divisors on every source and limit component in the affine pivot.
The normal and longitudinal slopes first exclude intersections at infinity.
Varying the marked point then avoids the finitely many translates meeting an
associated prime of each first cut, as well as the prescribed exceptions. -/
theorem fibreCentreChooseRegularSection {ι κ : Type} [Countable ι] [Countable κ] (K : ι → Type)
    [∀ j,Field (K j)] [∀ j,Algebra ℂ (K j)] (x : ∀ j,Fin 5 → K j)
    (unit : ∀ j a,x j a ≠ 0) (deg : ι → ℕ) (surf : ∀ j,projectedDegree (x j) 2 (deg j))
    (I : κ → Ideal A₅) [∀ a,(I a).IsPrime] (dim : ∀ a,affineDimension (I a)=3)
    (hom : ∀ a P, P∈I a → ∀ n,homogeneousComponent n P∈I a)
    (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : ∀ a (z : Fin 5 → ℂ), (∀ P∈I a,aeval z P=0) → ∀ t : ℂ, ∀ P∈I a,aeval (fun j => t*o j+z j) P=0)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (excluded : Set ℂ) (count : excluded.Countable) :
    ∃ L : FibreCentreProperSection K x I o i k h excluded,
      (∀ j, fibreCentreRegularCuts (RingHom.ker (fibreBoundaryBaseEvaluation (x j) i).toRingHom) k h L.c L.b L.d) ∧
      ∀ a, fibreCentreRegularCuts ((I a).map (TauCeti.dehomogenize i).toRingHom) k h L.c L.b L.d := by
  classical
  let J : ι ⊕ κ → Ideal A₄ := Sum.elim (fun j => RingHom.ker (fibreBoundaryBaseEvaluation (x j) i).toRingHom)
    (fun a => RingHom.ker (fibreBoundaryBaseEvaluation (genericPoint (I a)) i).toRingHom)
  let inf := Sum.elim (fun j => fibreCentreNoInfinity (x j) i k h)
    (fun a => fibreCentreNoInfinity (genericPoint (I a)) i k h)
  have live (a) := fibreCentreConeCoordinates (I a) (hom a) o ou (cone a)
  have opens (a) : fibreCentreSlopeOpens fun d b => inf a d b ∧
      ∃ E : Set ℂ,E.Finite ∧ ∀ c∉E,parallelCuts (J a) k h d b c := by
    cases a with
    | inl j =>
      apply parallelOpens (x j) (unit j) _ i k h
      exact fibreCentreBaseChartDimension (x j) (surf j)
    | inr a =>
      exact parallelOpens (genericPoint (I a)) (live a)
        (fun r => fibreCentreConeChartDimension (I a) (dim a) (hom a) r (live a r)) i k h
  obtain ⟨d,b,tr,all⟩ := fibreCentreCommonSlopes _ opens (fun a => o (i.succAbove (k.succAbove a))) h (ou _)
  choose E finite good using fun a => (all a).2
  let bad := excluded ∪ ⋃ a,E a
  have small : bad.Countable := count.union (Set.countable_iUnion (fun a => (finite a).countable))
  obtain ⟨c,hc,away⟩ := fibreCentreAvoidOtherCones o ou i k bad small I dim hom cone
  have cuts (a) := good a c (fun mem => hc (Or.inr (Set.mem_iUnion.mpr ⟨a,mem⟩)))
  refine ⟨⟨c,b,d,fun he => hc (Or.inl he),tr,fun j => (cuts (.inl j)).2,fun j => (all (.inl j)).1,
    fun a => ?_,fun a => (all (.inr a)).1,fun a ne => away a ne h b d⟩,fun j => (cuts (.inl j)).1,fun a => ?_⟩
  · rw [fibreCentreConePlaneIdeal (I a) (hom a) i (live a i)]
    exact (cuts (.inr a)).2
  · rw [fibreCentreConeChartIdeal (I a) (hom a) i (live a i)]
    exact (cuts (.inr a)).1

end
end SquareFreeQuintic
