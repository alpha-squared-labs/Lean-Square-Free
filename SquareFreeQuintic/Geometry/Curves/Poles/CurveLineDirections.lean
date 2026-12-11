/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveLinearImage

/-! The five separate poles of a line image in the quadratic projection case. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Finset Submodule
noncomputable section

/-- On a rank-two left image the normalized coordinates are affine linear
in the actual coordinate a₁. Each of the four nonconstant affine forms has
a zero at which all other coordinates are nonzero; a₀ is constant one. -/
theorem curveLineDirections {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.a)=1) (line : Module.finrank ℂ (span ℂ (Set.range D.a))=2) :
    Transcendental ℂ (D.a 1) ∧ ∃ p : Fin 5 → ℂ[X],(∀ i,(p i).natDegree≤1) ∧
      (∀ i,aeval (D.a 1) (p i)=D.a i) ∧ p 0=1 ∧ p 1=X ∧
      ∀ i,i≠0 → ∃ z : ℂ,(p i).eval z=0 ∧ ∀ j,j≠i → (p j).eval z≠0 := by
  classical
  let φ := algebraMap ℂ K
  have different (i j : Fin 5) (ne : i≠j) : ∀ c : ℂ,c • D.a i≠D.a j := by
    have li := (branchCoordinates D D.a (Or.inl rfl) 1 (by simpa using dim)).2 {i,j} (by simp [line,ne])
    apply (linearIndepOn_pair_iff D.a ne (D.unitCoords i).1).mp
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      (show LinearIndepOn ℂ D.a (↑({i,j} : Finset (Fin 5)) : Set (Fin 5)) from li)
  have tr : Transcendental ℂ (D.a 1) := by
    intro alg
    have mem := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at mem
    obtain ⟨c,eqn⟩ := IntermediateField.mem_bot.mp mem
    exact different 0 1 (by decide) c (by simpa [D.normalized.1,Algebra.smul_def] using eqn)
  let a : Fin 2 → K := ![D.a 1,D.a 0]
  have li : LinearIndependent ℂ a := linearIndependent_fin2.mpr ⟨(D.unitCoords 0).1,different 0 1 (by decide)⟩
  let W := span ℂ (Set.range D.a)
  let : Module.Finite ℂ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  have full : span ℂ (Set.range a)=W := Submodule.eq_of_le_of_finrank_eq
    (span_mono (by rintro _ ⟨j,rfl⟩; fin_cases j <;> exact Set.mem_range_self _)) (by simp [finrank_span_eq_card li,W,line])
  have repr (i) : ∃ c : Fin 2 → ℂ,∑ j,c j • a j=D.a i :=
    (mem_span_range_iff_exists_fun ..).mp (full ▸ (subset_span (Set.mem_range_self i) : D.a i∈W))
  choose c coords using repr
  let t := D.a 1
  let p (i) := C (c i 0)*X+C (c i 1)
  have ev (i) : aeval t (p i)=D.a i := by
    simpa only [p,map_add,map_mul,aeval_C,aeval_X,a,t,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Algebra.smul_def,D.normalized.1,mul_one] using coords i
  have ncoeff (i) (nz : i≠0) : c i 0≠0 := by
    intro dead
    apply different 0 i nz.symm (c i 1)
    simpa [Algebra.smul_def,p,dead,D.normalized.1] using ev i
  refine ⟨tr,p,fun i => (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp)),ev,?_,?_,?_⟩
  · apply transcendental_iff_injective.mp tr
    rw [ev,map_one,D.normalized.1]
  · apply transcendental_iff_injective.mp tr
    rw [ev,aeval_X]
  intro i ni
  let z := -c i 1/c i 0
  have root : (p i).eval z=0 := by simp [p,z]; field_simp [ncoeff i ni]; ring
  refine ⟨z,root,?_⟩
  intro j ne dead
  have factor (k) (h : (p k).eval z=0) : D.a k=φ (c k 0)*(t-φ z) := by
    have hz : c k 0*z+c k 1=0 := by simpa only [p,eval_add,eval_mul,eval_C,eval_X] using h
    have eqn := congrArg φ hz
    simp only [map_add,map_mul,map_zero] at eqn
    rw [←ev]
    simp only [p,map_add,map_mul,aeval_C,aeval_X,←show φ=algebraMap ℂ K from rfl]
    linear_combination eqn
  apply different i j ne.symm (c j 0/c i 0)
  rw [factor i root,factor j dead,Algebra.smul_def]
  rw [map_div₀ (algebraMap ℂ K)]
  change φ (c j 0)/φ (c i 0)*(φ (c i 0)*(t-φ z))=_
  field_simp [show φ (c i 0)≠0 from (map_ne_zero φ).mpr (ncoeff i ni)]

end
end SquareFreeQuintic
