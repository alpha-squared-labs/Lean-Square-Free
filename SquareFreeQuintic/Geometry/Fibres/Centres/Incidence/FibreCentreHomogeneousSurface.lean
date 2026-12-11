/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentrePencilInfinity
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! The homogeneous vanishing ideal of the original projected generic point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Kernel on the cone over the actual projected generic point. The extra
indeterminate records the homogeneous degree of every coefficient. -/
def fibreCentreSurfaceIdeal {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) : Ideal A₅ :=
  RingHom.ker ((aeval (R := K) (fun j => Polynomial.C (x j)*Polynomial.X)).toRingHom.comp (map (algebraMap ℂ K)))

instance fibreCentreSurfacePrime {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) :
    (fibreCentreSurfaceIdeal x).IsPrime := RingHom.ker_isPrime _

private theorem componentCriterion {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (P : A₅) :
    P∈fibreCentreSurfaceIdeal x ↔ ∀ n,aeval x (homogeneousComponent n P)=0 := by
  change (aeval (fun j => Polynomial.C (x j)*Polynomial.X) (map (algebraMap ℂ K) P))=0 ↔ _
  constructor
  · intro eqn n
    have h := congrArg (fun f : Polynomial K => f.coeff n) eqn
    rw [aeval_def]
    simpa only [coeff_aeval_C_mul_X,←map_homogeneousComponent,eval_map,Polynomial.coeff_zero] using h
  · intro eqn
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [coeff_aeval_C_mul_X,←map_homogeneousComponent,eval_map,Polynomial.coeff_zero]
    exact eqn n

/-- On any homogeneous equation the cone kernel tests the original projective point. -/
theorem fibreCentreSurfaceEquation {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (P : A₅) {n : ℕ} (degree : P.IsHomogeneous n) : P∈fibreCentreSurfaceIdeal x ↔ aeval x P=0 := by
  rw [componentCriterion]
  constructor
  · intro eqn
    simpa only [homogeneousComponent_eq_self degree] using eqn n
  · intro eqn m
    rw [homogeneousComponent_of_mem degree]
    split_ifs <;> simp [eqn]

/-- The full ideal is closed under homogeneous components. -/
theorem fibreCentreSurfaceHomogeneous {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (P : A₅) (mem : P∈fibreCentreSurfaceIdeal x) (n : ℕ) : homogeneousComponent n P∈fibreCentreSurfaceIdeal x :=
  (fibreCentreSurfaceEquation x _ (homogeneousComponent_isHomogeneous n P)).mpr ((componentCriterion x P).mp mem n)

/-- The normalized generic point of the cone ideal and the input point
have the same vanishing homogeneous equations and no-infinity test. -/
theorem fibreCentreSurfaceInfinity {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (i : Fin 5) (k : Fin 4) (h : Fin 3) (b : Fin 3 → ℂ) (d : Fin 2 → ℂ)
    (away : fibreCentreNoInfinity x i k h d b) : fibreCentreNoInfinity (genericPoint (fibreCentreSurfaceIdeal x)) i k h d b := by
  intro z lies
  apply away z
  intro F n hn van
  apply lies F n hn
  exact (aeval_genericPoint_eq_zero_iff _ _).mpr ((fibreCentreSurfaceEquation x F hn).mpr van)

/-- Dehomogenizing the cone kernel recovers precisely the original
affine surface ideal used for the pivot multiplicities. -/
theorem fibreCentreSurfaceChart {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5) (live : x i≠0) :
    (fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize i).toRingHom =
      RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom := by
  let f := fibreBoundaryBaseEvaluation x i
  let δ := TauCeti.dehomogenize (R := ℂ) i
  have iff (P : A₅) (n : ℕ) (hn : P.IsHomogeneous n) : f (δ P)=0 ↔ P∈fibreCentreSurfaceIdeal x :=
    (fibreCentreChartHomogeneous x i live P hn).trans (fibreCentreSurfaceEquation x P hn).symm
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro P hp
    change f (δ P)=0
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum,map_sum]
    exact Finset.sum_eq_zero fun n _ => (iff _ n (homogeneousComponent_isHomogeneous n P)).mpr (fibreCentreSurfaceHomogeneous x P hp n)
  · intro p hp
    obtain ⟨P,hP,rfl⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := p) le_rfl
    exact Ideal.mem_map_of_mem _ ((iff _ _ hP).mp hp)

end
end SquareFreeQuintic
