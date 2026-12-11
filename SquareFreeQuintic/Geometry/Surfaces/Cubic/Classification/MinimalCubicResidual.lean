/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicPlaneIdeal
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicQuadrics
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedConeDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! The residual plane of two independent quadrics containing a nondegenerate cubic surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "Poly₅" => MvPolynomial (Fin 5) ℂ
local notation "Lin" => homogeneousSubmodule (Fin 5) ℂ 1
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In a degree-four intersection, a cubic component leaves a degree-one component.
The degree formula includes the generic lengths of all top components. -/
theorem minimalCubicResidualComponent (I J : Ideal Poly₅) [J.IsPrime]
    (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I) (sub : I≤J)
    (dimI : affineDimension I=3) (degI : affineDegree I=4)
    (dimJ : affineDimension J=3) (degJ : affineDegree J=3) :
    ∃ K : Ideal Poly₅,K.IsPrime ∧ I≤K ∧ affineDimension K=3 ∧ affineDegree K=1 ∧
      ∀ f∈K,∀ n,homogeneousComponent n f∈K := by
  classical
  obtain ⟨T,mem,components,degree⟩ := fibreCentreDegreeAssociativity I hom (h := 2) dimI
  let j : PrimeSpectrum Poly₅ := ⟨J,inferInstance⟩
  let w (p : PrimeSpectrum Poly₅) := (coneLocalQuotientLength I p).toNat
  let d (p : PrimeSpectrum Poly₅) := affineDegree p.asIdeal
  have hj : j∈T := (mem j).mpr ⟨sub,dimJ⟩
  have dj : d j=3 := degJ
  change affineDegree I=∑ p∈T,(w p:ℚ)*d p at degree
  rw [degI] at degree
  obtain ⟨p,hp,diff⟩ : ∃ p∈T,p≠j := by
    by_contra! all
    have single : T={j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,all⟩
    rw [single,Finset.sum_singleton,dj] at degree
    have nat : 4=w j*3 := by exact_mod_cast degree
    omega
  have bounds (q) (hq : q∈T) : 1≤(w q:ℚ) ∧ 1≤d q :=
    ⟨by exact_mod_cast (components q hq).2.2.2,one_le_affineDegree _ q.isPrime.ne_top⟩
  have subT : ({p,j} : Finset _)⊆T := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hj)
  have sumle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (w q:ℚ)*d q) subT
    (fun q hq _ => mul_nonneg (by positivity) (zero_le_one.trans (bounds q hq).2))
  rw [Finset.sum_insert (by simpa using diff),Finset.sum_singleton,←degree,dj] at sumle
  have small := (bounds p hp).2
  have mul := le_mul_of_one_le_left (zero_le_one.trans small) (bounds p hp).1
  obtain ⟨wp,_⟩ := bounds j hj
  exact ⟨p.asIdeal,p.isPrime,((mem p).mp hp).1,((mem p).mp hp).2,le_antisymm (by linarith) small,(components p hp).2.1⟩

private theorem irreducibleQuadric {K : Type*} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (ind : LinearIndependent ℂ x) (P : Poly₅) (pn : P≠0)
    (hd : P.IsHomogeneous 2) (van : aeval x P=0) : Irreducible P := by
  have deg := hd.totalDegree pn
  refine ⟨fun u => (by omega : P.totalDegree≠0) ((isUnit_iff_totalDegree_eq_zero pn).mp u),?_⟩
  intro a b eqn
  by_contra! nu
  have nz : a*b≠0 := eqn ▸ pn
  have an := left_ne_zero_of_mul nz
  have bn := right_ne_zero_of_mul nz
  have h : (a*b).IsHomogeneous 2 := eqn ▸ hd
  rw [eqn,totalDegree_mul_of_isDomain an bn] at deg
  have aPos := mt (isUnit_iff_totalDegree_eq_zero an).mpr nu.1
  have bPos := mt (isUnit_iff_totalDegree_eq_zero bn).mpr nu.2
  have impossible (f : Poly₅) (nzf : f≠0) (lin : f.IsHomogeneous 1) (v : aeval x f=0) : False := by
    let z : Lin := ⟨f,lin⟩
    have zero : z=0 := (minimalCubicLinearForms x ind).1 (show aeval x f=aeval (R := ℂ) x 0 by simpa using v)
    exact nzf (congrArg Subtype.val zero)
  rw [eqn,map_mul,mul_eq_zero] at van
  rcases van with va|vb
  · exact impossible a an ((show a.totalDegree=1 by omega) ▸ h.of_mul_left bn) va
  · exact impossible b bn ((show b.totalDegree=1 by omega) ▸ h.of_mul_right an) vb

/-- Two independent quadrics through a nondegenerate generic point cut a
three-dimensional affine cone of degree four. -/
theorem minimalCubicQuadricIntersection {K : Type*} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (ind : LinearIndependent ℂ x) (P Q : Poly₅)
    (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2) (indPQ : LinearIndependent ℂ ![P,Q])
    (vp : aeval x P=0) :
    affineDimension (Ideal.span {P,Q})=3 ∧ affineDegree (Ideal.span {P,Q})=4 := by
  let T := Ideal.span ({P} : Set Poly₅)
  let J := T⊔Ideal.span {Q}
  have pn : P≠0 := indPQ.ne_zero (0 : Fin 2)
  have qn : Q≠0 := indPQ.ne_zero (1 : Fin 2)
  have dp := hP.totalDegree pn
  have dq := hQ.totalDegree qn
  have prime : T.IsPrime := (Ideal.span_singleton_prime pn).mpr (irreducibleQuadric x ind P pn hP vp).prime
  have outside : Q∉T := by
    intro mem
    obtain ⟨b,eqn⟩ := Ideal.mem_span_singleton.mp mem
    have bn := right_ne_zero_of_mul (eqn ▸ qn : P*b≠0)
    rw [eqn,totalDegree_mul_of_isDomain pn bn] at dq
    obtain ⟨c,hc⟩ : ∃ c,b=C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
    exact (LinearIndependent.pair_iff' pn).mp indPQ c (by rw [smul_eq_C_mul,eqn,hc,mul_comm])
  have colon : T.colon {Q}=T := le_antisymm
    (fun _ ha => (prime.mem_or_mem (Submodule.mem_colon_singleton.mp ha)).resolve_right outside) Ideal.le_colon
  have homogeneousT := (graded T).mpr (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨2,hP⟩))
  let H := coordinateHilbert T
  have four : affineDimension T=4 := affineDimension_hypersurface P pn (by omega)
  have two : affineDegree T=2 := (affineDegree_hypersurface P pn (by omega)).trans (by rw [dp]; norm_num)
  have top : H.coeff 4=2/24 := by
    rw [affineDegree,four] at two
    norm_num [Nat.factorial] at two
    change 24*H.coeff 4=2 at two
    linarith
  have eqn := congrArg (Polynomial.taylor (-2 : ℚ)) (fibreCentreHilbertColonPolynomial T homogeneousT hQ)
  rw [map_add,colon] at eqn
  norm_num only [Nat.cast_ofNat,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero] at eqn
  have form : coordinateHilbert J=H-Polynomial.taylor (-2) H := by
    change H=coordinateHilbert J+_ at eqn
    exact eq_sub_of_add_eq eqn.symm
  have upper : (coordinateHilbert J).natDegree≤3 := by
    rw [form]; exact hilbert_difference_degree H (-2) 3 four.le
  have lead : (coordinateHilbert J).coeff 3=4/6 := by
    rw [form,hilbert_difference_coeff H 2 3 four.le]
    norm_num [top]
  have dim : affineDimension J=3 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper (lead ▸ by norm_num)
  have same : Ideal.span {P,Q}=J := by rw [Ideal.span_insert]
  rw [same]
  refine ⟨dim,?_⟩
  rw [affineDegree,dim,lead]
  norm_num [Nat.factorial]

/-- For a normalized integral cubic surface in the original projective
four-space, two independent quadric equations suffice for the scroll/cone classification. -/
theorem minimalCubicChartOfTwoQuadrics {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (hx : LinearIndependent ℂ x) (hd : projectedDegree x 2 3)
    (P Q : Poly₅) (hP : P.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2)
    (ind : LinearIndependent ℂ ![P,Q]) (vp : aeval x P=0) (vq : aeval x Q=0) :
    minimalCubicChart x := by
  let J := fibreCentreSurfaceIdeal x
  let I := Ideal.span ({P,Q} : Set Poly₅)
  have sub : I≤J := Ideal.span_le.mpr (Set.insert_subset ((fibreCentreSurfaceEquation x _ hP).mpr vp)
    (Set.singleton_subset_iff.mpr ((fibreCentreSurfaceEquation x _ hQ).mpr vq)))
  have hom := (graded I).mpr (Ideal.homogeneous_span _ _ (by
    rintro _ (rfl|h)
    · exact ⟨2,hP⟩
    · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨2,hQ⟩))
  obtain ⟨dim,deg⟩ := minimalCubicQuadricIntersection x hx P Q hP hQ ind vp
  obtain ⟨dj,ej⟩ := fibreCentreProjectedConeDegree x one 3 (by decide) hd
  obtain ⟨R,prime,contains,dr,er,hr⟩ := minimalCubicResidualComponent I J hom sub dim deg dj ej
  let _ := prime
  obtain ⟨L,M,normals,eqn⟩ := minimalCubicDegreeOnePlane R dr hr er
  exact minimalCubicChartOfPlaneQuadrics x hx P Q hP hQ ind vp vq L M normals
    (eqn ▸ contains (Ideal.subset_span (by simp))) (eqn ▸ contains (Ideal.subset_span (by simp)))

end
end SquareFreeQuintic
