/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreSectionDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import Mathlib.Tactic

/-! Zero-dimensional homogeneous cones and the line at infinity of a general section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- A zero-dimensional graded cone contains a common positive power of
every coordinate, even when all of its scheme structure is at the vertex. -/
theorem fibreCentreZeroConePowers (H : Ideal A) (hom : ∀ f∈H,∀ n,homogeneousComponent n f∈H)
    (dim : affineDimension H=0) : ∃ n : ℕ,0<n ∧ ∀ j : Fin r,X j^n∈H := by
  obtain ⟨N,poly⟩ := eventually_atTop.mp (coordinateHilbert_eventually H)
  have const := Polynomial.eq_C_of_natDegree_eq_zero (p := coordinateHilbert H) dim
  have same : fibreCentreHilbert H N=fibreCentreHilbert H (N+1) := by
    apply Nat.cast_injective (R := ℚ)
    rw [show (fibreCentreHilbert H N : ℚ)=_ from poly N le_rfl,
      show (fibreCentreHilbert H (N+1) : ℚ)=_ from poly _ (Nat.le_succ N),const,Polynomial.eval_C,Polynomial.eval_C]
  let π := Ideal.Quotient.mkₐ ℂ H
  let V := (homogeneousSubmodule (Fin r) ℂ (N+1)).map π.toLinearMap
  let _ : Module.Finite ℂ (homogeneousSubmodule (Fin r) ℂ (N+1)) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have inc := fibreCentreGradedIncrement H hom N
  change fibreCentreHilbert H N+Module.finrank ℂ V=fibreCentreHilbert H (N+1) at inc
  have : Subsingleton V := Module.finrank_zero_iff.mp (by omega : Module.finrank ℂ V=0)
  refine ⟨N+1,by omega,fun j => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  let v : V := ⟨π (X j^(N+1)),_,isHomogeneous_X_pow ..,rfl⟩
  exact congrArg Subtype.val (Subsingleton.elim v 0)

private theorem doubleHom (H : Ideal A) (hom : ∀ f∈H,∀ n,homogeneousComponent n f∈H)
    (x y : A) (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1) :
    ∀ f∈fibreCentreCutIdeal H [x,y],∀ n,homogeneousComponent n f∈fibreCentreCutIdeal H [x,y] :=
  fibreCentreLinearCutHomogeneous _ (fibreCentreLinearCutHomogeneous H hom x hx) y hy

/-- Two filter-regular hyperplanes remove every cone of dimension at most
two from every affine chart. The bounded nilpotence assertion holds before
passing to a chart. -/
theorem fibreCentreLowerConeCut (H : Ideal A) (hom : ∀ f∈H,∀ n,homogeneousComponent n f∈H) (dim : affineDimension H≤2)
    (x y : A) (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1)
    (rx : fibreCentreFilterRegular H x) (ry : fibreCentreFilterRegular (H⊔Ideal.span {x}) y) :
    ∃ n : ℕ,0<n ∧ ∀ j : Fin r,X j^n∈fibreCentreCutIdeal H [x,y] := by
  have d := fibreCentreFilterRegularDimension H hom x hx rx 1 dim
  have dim' := fibreCentreFilterRegularDimension _ (fibreCentreLinearCutHomogeneous H hom x hx) y hy ry 0 d
  exact fibreCentreZeroConePowers _ (doubleHom H hom x y hx hy) (Nat.eq_zero_of_le_zero dim')

/-- A pivot missing every top component cuts a cone of dimension three
down to dimension at most two. This includes cones with embedded primes. -/
theorem fibreCentreInfinityDimension (H : Ideal A) (hom : ∀ f∈H,∀ n,homogeneousComponent n f∈H)
    (dim : affineDimension H=3) (i : Fin r) (live : ∀ p : PrimeSpectrum A,H≤p.asIdeal → affineDimension p.asIdeal=3 → X i∉p.asIdeal) :
    affineDimension (H⊔Ideal.span {X i})≤2 := by
  let U := H⊔Ideal.span {X i}
  have hu := fibreCentreLinearCutHomogeneous H hom (X i) (isHomogeneous_X ..)
  by_contra! high
  have upper := (fibreCentreQuotientDimension (le_sup_left : H≤U)).trans dim.le
  have dU : affineDimension U=3 := le_antisymm upper (show 2<affineDimension U from high)
  obtain ⟨L,pr,coeff,_⟩ := fibreCentreHomogeneousPrimeFactors U hu
  have zero : ∀ p∈L,(coordinateHilbert p.asIdeal).coeff 3=0 := by
    intro p hp
    have bd := (fibreCentreQuotientDimension (pr p hp).1).trans dU.le
    have small : affineDimension p.asIdeal<3 := lt_of_le_of_ne bd (fun eqn =>
      live p (le_sup_left.trans (pr p hp).1) eqn ((pr p hp).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    exact Polynomial.coeff_eq_zero_of_natDegree_lt small
  have lead := coeff 3 dU.le
  rw [List.map_congr_left zero] at lead
  simp only [List.map_const',List.sum_replicate,nsmul_zero] at lead
  have nz : coordinateHilbert U≠0 := by rintro hz; change (coordinateHilbert U).natDegree=3 at dU; simp [hz] at dU
  exact Polynomial.leadingCoeff_ne_zero.mpr nz ((show (coordinateHilbert U).coeff 3=(coordinateHilbert U).leadingCoeff by
    rw [←show (coordinateHilbert U).natDegree=3 from dU,Polynomial.coeff_natDegree]).symm.trans lead)

end
end SquareFreeQuintic
