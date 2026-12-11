/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! Identifying the curve delivered by the degree budget inside a coordinate plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Submodule Module
noncomputable section
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

/-- An integral homogeneous curve in a coordinate plane is cut out there by one
irreducible homogeneous polynomial. Its total degree is the original Hilbert degree. -/
theorem minimalCubicPlaneCurveEquation (P : Ideal A₅) [P.IsPrime] (dim : affineDimension P=2)
    (hom : ∀ F∈P,∀ n,homogeneousComponent n F∈P) (e : Fin 3 ↪ Fin 5)
    (outside : ∀ i,i∉Set.range e → X i∈P) :
    ∃ F : A₃,Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      P.comap (rename e).toRingHom=Ideal.span {F} ∧ (F.totalDegree:ℚ)=affineDegree P := by
  let J := P.comap (rename e).toRingHom
  let _ : J.IsPrime := Ideal.IsPrime.comap _
  have polys : coordinateHilbert J=coordinateHilbert P := minimalCubicCoordinateHilbert P e outside
  have dimJ : affineDimension J=2 := (congrArg Polynomial.natDegree polys).trans dim
  have ne : J≠⊥ := by intro eqn; rw [eqn,bottomDim] at dimJ; omega
  obtain ⟨G,hG,nG⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr ne)
  obtain ⟨F,irr,zero⟩ := exists_irreducible_in_kernel (Ideal.Quotient.mk J) G (by simpa using nG)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hG)
  have mem := Ideal.Quotient.eq_zero_iff_mem.mp zero
  have pos := Nat.pos_of_ne_zero (mt (isUnit_iff_totalDegree_eq_zero irr.ne_zero).mpr irr.not_isUnit)
  let L := Ideal.span ({F} : Set A₃)
  let _ : L.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have dimL : affineDimension L=2 := affineDimension_hypersurface F irr.ne_zero pos
  have eqn : L=J := prime_same_dimension_eq L J (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)) dimL dimJ
  have comp : homogeneousComponent F.totalDegree F∈L := by
    rw [eqn]
    change rename e (homogeneousComponent _ _)∈P
    rw [rename_homogeneousComponent]
    exact hom _ mem _
  have nz := homogeneousComponent_totalDegree_ne_zero F irr.ne_zero
  obtain ⟨c,ec⟩ := Ideal.mem_span_singleton.mp comp
  have nc := right_ne_zero_of_mul (ec ▸ nz : F*c≠0)
  have hf := (ec ▸ homogeneousComponent_isHomogeneous F.totalDegree F : (F*c).IsHomogeneous F.totalDegree).of_mul_left nc
  refine ⟨F,irr,hf,eqn.symm,?_⟩
  have eqd : affineDegree L=F.totalDegree := affineDegree_hypersurface F irr.ne_zero pos
  rw [←eqd,eqn]
  simp only [affineDegree,affineDimension,polys]

/-- Below degree two, a two-dimensional cone prime in a coordinate plane is
exactly a two-dimensional complex linear subspace in the original five coordinates. -/
theorem minimalCubicSmallPlaneCurve (P : Ideal A₅) [P.IsPrime] (dim : affineDimension P=2)
    (hom : ∀ F∈P,∀ n,homogeneousComponent n F∈P) (e : Fin 3 ↪ Fin 5)
    (outside : ∀ i,i∉Set.range e → X i∈P) (small : affineDegree P<2) :
    ∃ W : Submodule ℂ V,finrank ℂ W=2 ∧ (W : Set V)=zeroLocus ℂ P := by
  obtain ⟨F,irr,hF,eqn,deg⟩ := minimalCubicPlaneCurveEquation P dim hom e outside
  have pos := Nat.pos_of_ne_zero (mt (isUnit_iff_totalDegree_eq_zero irr.ne_zero).mpr irr.not_isUnit)
  have lt : F.totalDegree<2 := by exact_mod_cast deg.trans_lt small
  have d : F.totalDegree=1 := by omega
  have lin : F∈span ℂ (Set.range (X : Fin 3 → A₃)) := by rw [←homogeneousSubmodule_one_eq_span_X]; exact d ▸ hF
  obtain ⟨c,rep⟩ := (mem_span_range_iff_exists_fun ..).mp lin
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := ∑ i,c i • LinearMap.proj i
  have value (z : Fin 3 → ℂ) : aeval z F=f z := by rw [←rep]; simp [f,smul_eq_C_mul]
  have nz : f≠0 := by
    intro zero
    apply irr.ne_zero
    apply MvPolynomial.funext
    intro z
    simpa only [aeval_eq_eval,zero,LinearMap.zero_apply,map_zero] using value z
  let E := Function.ExtendByZero.linearMap ℂ ℂ (e : Fin 3 → Fin 5)
  have inj : Function.Injective E := Function.extend_injective e.injective _
  have inside (v : Fin 3 → ℂ) (j) : E v (e j)=v j := e.injective.extend_apply v 0 j
  have off (v : Fin 3 → ℂ) (j) (out : j∉Set.range e) : E v j=0 := Function.extend_apply' (f := (e : Fin 3 → Fin 5)) v (0 : Fin 5 → ℂ) j out
  have dimW := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [Module.finrank_pi,Fintype.card_fin] at dimW
  refine ⟨f.ker.map E,(f.ker.equivMapOfInjective E inj).finrank_eq.symm.trans (by omega),?_⟩
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    have zero : aeval v F=0 := (value v).trans hv
    intro G hG
    have mem := (restrictMem P e outside G).mpr hG
    rw [eqn] at mem
    obtain ⟨B,eqB⟩ := Ideal.mem_span_singleton.mp mem
    have val := axisValue e (E v) (off v) G
    have same : E v ∘ e=v := funext (inside v)
    rw [←val,same,eqB,map_mul,zero,zero_mul]
  · intro hz
    have memF : F∈P.comap (rename e).toRingHom := eqn ▸ Ideal.mem_span_singleton_self F
    have val := hz (rename e F) memF
    rw [aeval_rename,value] at val
    refine ⟨z ∘ e,val,?_⟩
    funext j
    by_cases h : j∈Set.range e
    · obtain ⟨k,rfl⟩ := h; exact inside _ _
    · have zero := hz (X j) (outside j h)
      simpa only [off _ _ h,aeval_X] using zero.symm

end
end SquareFreeQuintic
