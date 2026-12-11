/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCurveOrbit
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Tactic

/-! Two conjugate curves in a cubic hyperplane section have degree one. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Module Submodule
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "Gr" => homogeneousSubmodule (Fin 5) ℂ
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem cutMinimal (I P : Ideal A₅) [I.IsPrime] [P.IsPrime]
    (dim : affineDimension I=3) (sub : I≤P) (dp : affineDimension P=2)
    (i : Fin 5) (live : X i∉I) (hit : X i∈P) : P∈(I⊔Ideal.span {X i}).minimalPrimes := by
  obtain ⟨J,hJ,le⟩ := Ideal.exists_minimalPrimes_le (J := P)
    (sup_le sub (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hit)) : I⊔Ideal.span {X i}≤P)
  let _ := hJ.isPrime
  have dj := proper_cut_component_dimension I J (X i) live hJ (h := 2) dim
  exact prime_same_dimension_eq J P le dj dp ▸ hJ

private theorem cutHomogeneous (I P : Ideal A₅) [P.IsPrime]
    (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I) (i : Fin 5)
    (minP : P∈(I⊔Ideal.span {X i}).minimalPrimes) :
    ∀ F∈P,∀ n,homogeneousComponent n F∈P := by
  let H := I⊔Ideal.span {X i}
  have hH : H.IsHomogeneous Gr := ((graded I).mp hom).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨1,isHomogeneous_X ..⟩))
  let J := (P.homogeneousCore Gr).toIdeal
  have inside : H≤J := by
    rw [←hH.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono Gr minP.le
  have eqn : P=J := le_antisymm (minP.2 ⟨(inferInstance : P.IsPrime).homogeneousCore,inside⟩
    (Ideal.toIdeal_homogeneousCore_le ..)) (Ideal.toIdeal_homogeneousCore_le ..)
  exact (graded P).mpr (eqn ▸ (P.homogeneousCore Gr).isHomogeneous)

/-- Under the common-curve hypothesis the five conjugate components are
distinct projective lines in their actual coordinate planes. Each coordinate
hyperplane contains the two lines incident to its index. -/
theorem minimalCubicCommonCurveLines {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (x : Fin 5 → K) (side : x=D.a ∨ x=D.b) (ind : LinearIndependent ℂ x) (deg : projectedDegree x 2 3)
    (P : Ideal A₅) [P.IsPrime] (sub : fibreCentreSurfaceIdeal x≤P) (dp : affineDimension P=2)
    (i j : Fin 5) (ij : i≠j) (hi : X i∈P) (hj : X j∈P) :
    ∀ k : Fin 5,∃ U W : Submodule ℂ V,U≠W ∧ finrank ℂ U=2 ∧ finrank ℂ W=2 ∧
      (∀ z∈U,fibreCentreOnProjectedSurface x z) ∧ (∀ z∈W,fibreCentreOnProjectedSurface x z) ∧
      (∀ z∈U,z k=0) ∧ (∀ z∈W,z k=0) := by
  classical
  let I := fibreCentreSurfaceIdeal x
  have one : x 0=1 := side.elim (fun h => h ▸ D.normalized.1) (fun h => h ▸ D.normalized.2)
  obtain ⟨dim,dI⟩ := fibreCentreProjectedConeDegree x one 3 (by decide) deg
  change affineDegree I=3 at dI
  have live (a : Fin 5) : X a∉I := fun mem => ind.ne_zero a
    (by simpa using (fibreCentreSurfaceEquation x _ (isHomogeneous_X ..)).mp mem)
  obtain ⟨ρ,d,Q,nz,all⟩ := minimalCubicCurveOrbit D x side ind deg P sub dp i j ij hi hj
  let _ (s) : (Q s).IsPrime := (all s).1
  have gap : ∀ s d : Fin 5,d≠0 → s-d≠s ∧ s-d≠s+d := by decide
  have diff (s) : Q s≠Q (s-d) := by
    intro eqn
    have mem := ((all (s-d)).2.2.2.2 _).mpr (Or.inl rfl)
    rw [←eqn] at mem
    exact (((all s).2.2.2.2 _).mp mem).elim (gap s d nz).1 (gap s d nz).2
  have minimal (s v) (hit : v=s ∨ v=s+d) := cutMinimal I (Q s) dim (all s).2.1 (all s).2.2.1
    (ρ v) (live _) (((all s).2.2.2.2 _).mpr hit)
  have small : affineDegree P<2 := by
    let s : Fin 5 := 0
    let C : Fin 2 → Ideal A₅ := ![Q s,Q (s-d)]
    have mem (b : Fin 2) : C b∈(I⊔Ideal.span {X (ρ s)}).minimalPrimes := by
      fin_cases b
      · exact minimal s s (Or.inl rfl)
      · exact minimal (s-d) s (Or.inr (sub_add_cancel s d).symm)
    have inj : Function.Injective C := by
      intro a b eqn
      fin_cases a <;> fin_cases b <;> first | rfl | exact (diff s eqn).elim | exact (diff s eqn.symm).elim
    have bound := proper_cut_sum_affineDegree_le I (X (ρ s)) (live _) (h := 2) dim C mem inj
    simp only [C,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      totalDegree_X,dI,one_mul,Nat.cast_one,(all s).2.2.2.1,(all (s-d)).2.2.2.1] at bound
    linarith
  have lines (s) : ∃ W : Submodule ℂ V,finrank ℂ W=2 ∧ (W : Set V)=zeroLocus ℂ (Q s) := by
    let S := Finset.univ \ ({ρ s,ρ (s+d)} : Finset (Fin 5))
    have ne : s≠s+d := fun h => nz (add_left_cancel (show s+d=s+0 by simpa only [add_zero] using h.symm))
    have card : S.card=3 := by
      rw [show S=Finset.univ \ {ρ s,ρ (s+d)} from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [ρ.injective.ne ne]
    obtain ⟨e,he⟩ := enumerateAxes S card
    have outside (k) (h : k∉Set.range e) : X k∈Q s := by
      have eqn : k=ρ s ∨ k=ρ (s+d) := by
        have miss := (he k).not.mp h
        simp [S] at miss
        tauto
      rcases eqn with rfl|rfl
      · exact ((all s).2.2.2.2 _).mpr (Or.inl rfl)
      · exact ((all s).2.2.2.2 _).mpr (Or.inr rfl)
    exact minimalCubicSmallPlaneCurve (Q s) (all s).2.2.1
      (cutHomogeneous I (Q s) (fibreCentreSurfaceHomogeneous x) _ (minimal s s (Or.inl rfl)))
      e outside ((all s).2.2.2.1.trans_lt small)
  choose W rank locus using lines
  have lies (s z) (hz : z∈W s) : fibreCentreOnProjectedSurface x z := by
    intro F n hF van
    exact (locus s ▸ hz : z∈zeroLocus ℂ (Q s)) F ((all s).2.1 ((fibreCentreSurfaceEquation x F hF).mpr van))
  have off (s v) (coord : v=s ∨ v=s+d) (z) (hz : z∈W s) : z (ρ v)=0 := by
    simpa using (locus s ▸ hz : z∈zeroLocus ℂ (Q s)) (X (ρ v)) (((all s).2.2.2.2 _).mpr coord)
  intro k
  obtain ⟨s,rfl⟩ := ρ.surjective k
  refine ⟨W s,W (s-d),?_,rank _,rank _,lies _,lies _,off s s (Or.inl rfl),off _ s (Or.inr (sub_add_cancel s d).symm)⟩
  intro eqn
  apply diff s
  rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Q s),
    ←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Q (s-d)),←locus,←locus,eqn]

end
end SquareFreeQuintic
