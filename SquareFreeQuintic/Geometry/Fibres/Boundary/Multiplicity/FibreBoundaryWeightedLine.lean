/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryCoordinateVertices
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Actual generic points of coordinate lines and a common nonconstant pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing Filter
open scoped Topology
noncomputable section

/-- Coordinates of the line ij on the affine slice Σ cₖ zₖ = 1.
The parameter is cᵢzᵢ. -/
def fibreBoundaryLineCoordinates (c : Fin 5 → ℂ) (i j k : Fin 5) : Polynomial ℂ :=
  if k = i then Polynomial.C ((c i)⁻¹)*Polynomial.X
  else if k = j then Polynomial.C ((c j)⁻¹)*(1-Polynomial.X) else 0

/-- A normalized affine coordinate is nonzero at the generic line point
exactly for the two endpoints of that line. -/
theorem fibreBoundaryLineCoordinateSupport (c : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0) (i j k : Fin 5) :
    fibreBoundaryLineCoordinates c i j k ≠ 0 ↔ k ∈ ({i,j} : Finset (Fin 5)) := by
  have diff : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := sub_ne_zero.mpr (by
    exact fun eqn => Polynomial.X_ne_C (1:ℂ) (by simpa using eqn.symm))
  by_cases ki : k = i
  · subst k; simp [fibreBoundaryLineCoordinates,units,Polynomial.X_ne_zero]
  by_cases kj : k = j
  · subst k; simp [fibreBoundaryLineCoordinates,ki,units,diff]
  · simp [fibreBoundaryLineCoordinates,ki,kj]

/-- If cᵢ is nonzero, evaluation at the generic line point covers all
univariate polynomials. This identifies its residue function field. -/
theorem fibreBoundaryLineEvaluationSurjective (c : Fin 5 → ℂ) (i j : Fin 5) (ci : c i ≠ 0) :
    Function.Surjective (aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)) := by
  let g := aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)
  let z := C (c i) * X i
  have param : g z = Polynomial.X := by simp [g,z,fibreBoundaryLineCoordinates,←mul_assoc,←Polynomial.C_mul,ci,Polynomial.algebraMap_eq]
  intro p
  refine ⟨Polynomial.aeval z p,?_⟩
  change g (Polynomial.aeval z p) = p
  rw [←Polynomial.aeval_algHom_apply g,param,Polynomial.aeval_X_left_apply]

private theorem linePencilValue (c label : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0) (i j : Fin 5) (ne : i ≠ j) :
    let w := ∑ k, C (label k*c k)*X k
    let L := aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)
    L w = Polynomial.C (label i)*Polynomial.X + Polynomial.C (label j)*(1-Polynomial.X) := by
  intro w L
  let term (k : Fin 5) := Polynomial.C (label k*c k)*fibreBoundaryLineCoordinates c i j k
  have eqn : L w = ∑ k, term k := by simp [L,w,term,Polynomial.algebraMap_eq]
  have split : ∑ k, term k = ∑ k ∈ ({i,j} : Finset _), term k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ off
    have ni : k ≠ i := fun eq => off (by simp [eq])
    have nj : k ≠ j := fun eq => off (by simp [eq])
    simp [term,fibreBoundaryLineCoordinates,ni,nj]
  rw [eqn,split,Finset.sum_pair ne]
  have cancel (k : Fin 5) (y : Polynomial ℂ) :
      Polynomial.C (label k*c k) * (Polynomial.C ((c k)⁻¹)*y) = Polynomial.C (label k)*y := by
    rw [←mul_assoc,←Polynomial.C_mul,mul_inv_cancel_right₀ (units k)]
  change Polynomial.C _ * (if i = i then _ else _) + Polynomial.C _ * (if j = i then _ else _) = _
  simp only [ite_true,ite_false,ne.symm,cancel]

/-- One linear pencil separates the generic direction of every pair of
vertices. On line ij it restricts to λⱼ+(λᵢ-λⱼ)T. -/
theorem fibreBoundaryCommonLinePencil (c label : Fin 5 → ℂ) (units : ∀ i, c i ≠ 0)
    (distinct : Function.Injective label) (i j : Fin 5) (ne : i ≠ j) :
    let w := ∑ k, C (label k*c k)*X k
    let L := aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)
    L w = Polynomial.C (label i-label j)*Polynomial.X+Polynomial.C (label j) ∧ Transcendental ℂ (L w) := by
  intro w L
  have calcSum := linePencilValue c label units i j ne
  have form : L w = Polynomial.C (label i-label j)*Polynomial.X+Polynomial.C (label j) := by rw [calcSum,map_sub]; ring
  refine ⟨form,?_⟩
  rw [form]
  have deg := Polynomial.natDegree_linear (b := label j) (sub_ne_zero.mpr (distinct.ne ne))
  apply Polynomial.transcendental
  · omega
  · exact mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (fun zero => by rw [zero,Polynomial.natDegree_zero] at deg; omega))

/-- Generic point of a contained coordinate line in the common surface chart. -/
def fibreBoundaryLinePoint (I : Ideal (MvPolynomial (Fin 5) ℂ)) (c : Fin 5 → ℂ) (i j : Fin 5)
    (contained : I ≤ RingHom.ker (aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)).toRingHom) :
    PrimeSpectrum (MvPolynomial (Fin 5) ℂ ⧸ I) :=
  let f := Ideal.Quotient.liftₐ I (aeval (fibreBoundaryLineCoordinates c i j)) contained
  ⟨RingHom.ker f.toRingHom,RingHom.ker_isPrime _⟩

/-- First-order normalized local length at a surface line generic point. -/
def fibreBoundaryLinePointLimit {A : Type} [CommRing A] (p : PrimeSpectrum A) (m : ℕ) : Prop :=
  let S := Localization.AtPrime p.asIdeal
  Tendsto (fun l : ℕ => ((Module.length S (S ⧸ (maximalIdeal S)^l)).toNat : ℝ)/(l:ℝ))
    atTop (𝓝 (m:ℝ))

/-- On the common chart a missing line contributes zero, and a contained
line contributes the Hilbert–Samuel multiplicity of its generic point. -/
def fibreBoundaryLineWeight {K : Type} [Field K] [Algebra ℂ K]
    (z : Fin 5 → K) (c : Fin 5 → ℂ) (i j : Fin 5) (m : ℕ) : Prop :=
  let I := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let C := I ≤ RingHom.ker (aeval (R := ℂ) (fibreBoundaryLineCoordinates c i j)).toRingHom
  (∀ h : C, fibreBoundaryLinePointLimit (fibreBoundaryLinePoint I c i j h) m) ∧ (¬ C → m = 0)

end
end SquareFreeQuintic
