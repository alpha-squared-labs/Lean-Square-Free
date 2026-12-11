/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicPencil
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! A pair of quadrics containing a residual plane gives the ruling pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule Module MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]
local notation "Poly₅" => MvPolynomial (Fin 5) ℂ
local notation "Lin" => homogeneousSubmodule (Fin 5) ℂ 1

/-- On a nondegenerate generic point, evaluating linear forms identifies them
with the span of the five original coordinates, including injectivity. -/
theorem minimalCubicLinearForms (x : Fin 5 → K) (hx : LinearIndependent ℂ x) :
    Function.Injective ((aeval x).toLinearMap.comp (Lin).subtype) ∧
    (Lin).map (aeval x).toLinearMap=span ℂ (Set.range x) := by
  let f := (aeval (R := ℂ) x).toLinearMap
  have image : (Lin).map f=span ℂ (Set.range x) := by
    rw [homogeneousSubmodule_one_eq_span_X,map_span,←Set.range_comp]
    simp [f,Function.comp_def]
  refine ⟨?_,image⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have mem : v.val∈span ℂ (Set.range (X : Fin 5 → Poly₅)) := by rw [←homogeneousSubmodule_one_eq_span_X]; exact v.property
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ..).mp mem
  have eqn := congrArg f hc
  have van : f v.val=0 := hv
  simp only [map_sum,map_smul,van] at eqn
  have xc : ∑ i,c i • x i=0 := by simpa [f] using eqn
  have zero := Fintype.linearIndependent_iff.mp hx c xc
  exact Subtype.ext (by simpa [zero] using hc.symm)

/-- Retaining the degree-two part of an equation in the ideal of a plane
gives a decomposition with linear coefficients. -/
theorem minimalCubicPlaneQuadric (L M : Lin) (Q : Poly₅) (hQ : Q.IsHomogeneous 2)
    (plane : Q∈Ideal.span {L.val,M.val}) :
    ∃ A B : Lin,Q=L.val*A.val+M.val*B.val := by
  obtain ⟨a,b,eqn⟩ := Ideal.mem_span_pair.mp plane
  have hom := congrArg (homogeneousComponent 2) eqn
  rw [map_add,L.property.homogeneousComponent_mul_right,M.property.homogeneousComponent_mul_right,
    homogeneousComponent_eq_self hQ] at hom
  refine ⟨⟨_,homogeneousComponent_isHomogeneous 1 a⟩,⟨_,homogeneousComponent_isHomogeneous 1 b⟩,?_⟩
  simpa [mul_comm] using hom.symm

/-- If two independent quadric equations of a nondegenerate surface also
vanish on a plane, their decompositions along the two plane equations
produce the ruling pencil and the actual projective coordinate change. -/
theorem minimalCubicChartOfPlaneQuadrics (x : Fin 5 → K) (hx : LinearIndependent ℂ x)
    (P Q : Poly₅) (pdeg : P.IsHomogeneous 2) (qdeg : Q.IsHomogeneous 2)
    (quadrics : LinearIndependent ℂ ![P,Q]) (vp : aeval x P=0) (vq : aeval x Q=0)
    (L M : Lin) (normals : LinearIndependent ℂ ![L,M])
    (pplane : P∈Ideal.span {L.val,M.val}) (qplane : Q∈Ideal.span {L.val,M.val}) :
    minimalCubicChart x := by
  classical
  obtain ⟨A,B,eqP⟩ := minimalCubicPlaneQuadric L M P pdeg pplane
  obtain ⟨C,D,eqQ⟩ := minimalCubicPlaneQuadric L M Q qdeg qplane
  let φ := aeval (R := ℂ) x
  let e := φ.toLinearMap.comp (Lin).subtype
  obtain ⟨inj,img⟩ := minimalCubicLinearForms x hx
  change Function.Injective e at inj
  have independent : LinearIndependent ℂ ![e L,e M] := by
    have h := normals.map' e (LinearMap.ker_eq_bot.mpr inj)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have ln : e L≠0 := independent.ne_zero (0 : Fin 2)
  let t := e M/e L
  have tr : Transcendental ℂ t := by
    intro alg
    have mem := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at mem
    obtain ⟨c,eqn⟩ := IntermediateField.mem_bot.mp mem
    have scaled : c • e L = e M := by rw [Algebra.smul_def,eqn]; exact div_mul_cancel₀ _ ln
    exact (LinearIndependent.pair_iff' ln).mp independent c scaled
  have pRel : e L*e A+e M*e B=0 := by simpa [eqP,map_add,map_mul,φ,e] using vp
  have qRel : e L*e C+e M*e D=0 := by simpa [eqQ,map_add,map_mul,φ,e] using vq
  let left : Fin 3 → Lin := ![L,-B,-D]
  let right : Fin 3 → Lin := ![M,A,C]
  have rows (i : Fin 3) : e (right i)=t*e (left i) := by
    fin_cases i
    · exact (div_mul_cancel₀ _ ln).symm
    · change e A=t*e (-B)
      rw [map_neg]; dsimp only [t]; field_simp; linear_combination pRel
    · change e C=t*e (-D)
      rw [map_neg]; dsimp only [t]; field_simp; linear_combination qRel
  have ind : LinearIndependent ℂ (e ∘ left) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    change ∑ j,c j • e (left j)=0 at h
    have lzero : ∑ j,c j • left j=0 := inj (by simpa only [map_sum,map_smul,map_zero] using h)
    have rzero : ∑ j,c j • right j=0 := by
      apply inj
      rw [map_sum,map_zero]
      simp only [map_smul,rows]
      have scaled := congrArg (LinearMap.mulLeft ℂ t) h
      simpa only [map_sum,map_smul,map_zero,LinearMap.mulLeft_apply] using scaled
    have lh := congrArg Subtype.val lzero
    have rh := congrArg Subtype.val rzero
    simp [Fin.sum_univ_three,left,right,Algebra.smul_def] at lh rh
    have poly : c 1 • P+c 2 • Q=0 := by
      rw [eqP,eqQ,Algebra.smul_def,Algebra.smul_def]
      simp only [MvPolynomial.algebraMap_eq]
      linear_combination L.val*rh - M.val*lh
    have rel : ∑ j : Fin 2, ![c 1,c 2] j • ![P,Q] j=0 := by simpa [Fin.sum_univ_two] using poly
    have z := Fintype.linearIndependent_iff.mp quadrics _ rel
    have c1 : c 1=0 := z 0
    have c2 : c 2=0 := z 1
    have c0 : c 0=0 := by
      have h0 : c 0 • e L=0 := by simpa [Fin.sum_univ_three,Function.comp_def,left,c1,c2] using h
      exact (smul_eq_zero.mp h0).resolve_right ln
    fin_cases i <;> assumption
  let W := span ℂ (Set.range (e ∘ left))
  let : FiniteDimensional ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have linear (v : Lin) : e v∈span ℂ (Set.range x) := img ▸ ⟨v.val,v.property,rfl⟩
  apply minimalCubicChartOfPencil x hx t tr W (by simp [W,finrank_span_eq_card ind])
    (span_le.mpr (Set.range_subset_iff.mpr (fun j => linear (left j))))
  change W≤(span ℂ (Set.range x)).comap (LinearMap.mulLeft ℂ t)
  apply span_le.mpr (Set.range_subset_iff.mpr ?_)
  intro j
  change t*e (left j)∈span ℂ (Set.range x)
  rw [←rows]
  exact linear (right j)

end
end SquareFreeQuintic
