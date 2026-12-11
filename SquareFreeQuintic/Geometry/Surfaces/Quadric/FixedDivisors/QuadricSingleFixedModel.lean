/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricSingleFixedPencilDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricAffineCofactorPencil
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineSectionDegree
import Mathlib.Tactic

/-! The affine moving member and the c = 1 intersection bound. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem pencilDenominatorGrade (θ : Fin 5 → ℂ) : (branchTimePencil θ).2 ∈ coneDegreeSpace 5 (2,1) := by
  have eq : branchTimeSection θ 0-branchTimeSection θ 1 = (branchTimePencil θ).2 := by
    simp [branchTimeSection]
  rw [← eq]
  exact (coneDegreeSpace 5 (2,1)).sub_mem (branchTimeSectionHomogeneous _ _) (branchTimeSectionHomogeneous _ _)

private theorem quotientTimesPowerInjective (F y : A) (coprime : IsRelPrime F y) (n : ℕ) :
    let q := Ideal.Quotient.mk (Ideal.span {F})
    Function.Injective (fun w : A ⧸ Ideal.span {F} => w*(q y)^n) := by
  intro q x x' same
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x'
  change q a*(q y)^n = q b*(q y)^n at same
  have dead : q ((a-b)*y^n) = 0 := by
    rw [map_mul,map_sub,map_pow,sub_mul,same,sub_self]
  have divides := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp dead)
  have sub := coprime.pow_right.dvd_of_dvd_mul_right divides
  have zero : q (a-b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr sub)
  exact sub_eq_zero.mp (by simpa only [map_sub] using zero)

set_option maxHeartbeats 1800000 in
open Classical in
/-- The affine primitive time pencil, after clearing the right coordinates,
has its degree paid by the moving part of the actual paired section. -/
theorem quadricAffineTimeDegreeLeMoving {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (endPoint : d 0 = 2) (p : Fin 2 → K)
    (ind : AlgebraicIndependent ℂ p) (s : K) (N L : A) (live : L ≠ 0) (rel : IsRelPrime N L)
    (points : Fin 2 → Fin 5 → ℂ) (k : Fin 5 → ℂ) (knz : ∀ i,k i ≠ 0)
    (ratio : aeval p N = D.n*aeval p L)
    (actual : ∀ i, aeval p (quadricSplitLeftForm points k i) = s*D.a i)
    (spans : ∀ j, quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (quadricSplitLeftForm points k)))
    (bad : Set ℂ) (finite : bad.Finite) (c : ℕ)
    (fixed : ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = c) :
    L.degreeOf 0+L.degreeOf 1 ≤ 4+d 1-5*c := by
  obtain ⟨bad₁,c',finite₁,counts⟩ := quadricTimeFixedAndMovingDegrees D full degree mixed endPoint
  obtain ⟨bad₂,finite₂,generic⟩ := quadricAffinePencilGeneric N L live rel (D.θ 0) points k knz
  obtain ⟨z,hz⟩ := ((finite.union finite₁).union finite₂).exists_notMem
  have good : c = c' := (fixed z (fun h => hz (Or.inl (Or.inl h))) 0).symm.trans
    ((counts z (fun h => hz (Or.inl (Or.inr h)))).1 0)
  let F := N-C z*L
  obtain ⟨liveF,degreeF,cop0,copA⟩ := generic z (fun h => hz (Or.inr h))
  let a := quadricSplitLeftForm points k
  let b := quadricAffineRightForm N L D.θ a
  let φ : BiPoly 5 →ₐ[ℂ] A := aeval (Sum.elim a b)
  obtain ⟨kernel,denom,members⟩ := quadricAffinePencilEvaluation D p ind s a actual N L ratio
  have copProd : IsRelPrime F (∏ j,a j^2) := IsRelPrime.prod_right fun j _ => (copA j).pow_right
  have copL : IsRelPrime F L := by
    intro w hw hl
    apply rel _ hl
    convert dvd_add hw (dvd_mul_of_dvd_right hl (C z)) using 1
    change N = N-C z*L+C z*L
    ring
  let f := branchTimeSection D.θ z
  let u := (branchTimePencil D.θ).2
  let J := branchTimeSectionIdeal D z
  have hom : J.IsHomogeneous (coneDegreeSpace 5) := (coneScaleKernelHomogeneous D.a D.b).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,branchTimeSectionHomogeneous D.θ z⟩))
  have linear := branchSurfaceSectionLinearHilbert D full.1 mixed 2 1 f
    (branchTimeSectionHomogeneous D.θ z) (branchTimeSectionLive D full.2.2.2 z)
  have ug : u ∈ coneDegreeSpace 5 (2,1) := pencilDenominatorGrade _
  obtain ⟨n,stability⟩ := coneSectionLeftDegreeOnOpen hom linear u ug
  let J' := J.colon {u^n}
  have left := coneLinearHilbertPrincipalColon hom linear (ug.pow n)
  have image : J ≤ (Ideal.span {F}).comap φ.toRingHom := by
    apply sup_le (kernel.trans (Ideal.comap_mono bot_le))
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change φ f ∈ Ideal.span {F}
    rw [members z,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have openImage : J' ≤ (Ideal.span {F}).comap φ.toRingHom := by
    intro G hG
    have prod : G*u^n ∈ J := by
      simpa only [J',Submodule.mem_colon_singleton,smul_eq_mul] using hG
    have divides : F ∣ φ G*(φ u)^n := by
      have v := image prod
      change φ (G*u^n) ∈ Ideal.span {F} at v
      rwa [Ideal.mem_span_singleton,map_mul,map_pow] at v
    have copU : IsRelPrime F (φ u) := by
      change φ (branchTimePencil D.θ).2 = L*∏ j,a j^2 at denom
      rw [show φ u = L*∏ j,a j^2 from denom]
      exact copL.mul_right copProd
    exact Ideal.mem_span_singleton.mpr (copU.pow_right.dvd_of_dvd_mul_right divides)
  have copRight : IsRelPrime F (φ (X (.inr (0 : Fin 5)))) := by
    rw [show φ (X (.inr (0 : Fin 5)))=b 0 from aeval_X ..]
    exact cop0.mul_right (IsRelPrime.prod_right fun j _ => (copA j).pow_right)
  have basis (j : Fin 4) : quadricAffineSegrePoint (X : Fin 2 → A) j ∈
      Submodule.span ℂ (Set.range (fun i : Fin 5 => φ (X (.inl i)))) := by
    simpa only [φ,aeval_X,Sum.elim_inl] using spans j
  have comparison := quadricAffineSectionLeftDegree left φ F liveF basis 0 openImage
    (quotientTimesPowerInjective F _ copRight)
  rw [show (coneLinearDegrees J').1 = _ from stability n le_rfl] at comparison
  have inBase : u ∈ branchTimeBase D := by
    rw [branchTimeBaseEqPencil D full.2.2.2]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp [u]))
  have subsetOnly : (coneMinimalComponents J).filter (fun p => u ∉ p.asIdeal) ⊆
      (coneMinimalComponents J).filter (fun p => ¬branchTimeBase D ≤ p.asIdeal) := by
    intro q hq
    obtain ⟨component,off⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨component,fun h => off (h inBase)⟩
  have inequality := sum_le_sum_of_subset_of_nonneg subsetOnly
    (f := fun q => (coneLocalQuotientLength J q).toNat*(coneLinearDegrees q.asIdeal).1) (fun _ _ _ => Nat.zero_le _)
  have budget := (counts z (fun h => hz (Or.inl (Or.inr h)))).2.2.2
  change (∑ q ∈ coneMinimalComponents J with ¬branchTimeBase D ≤ q.asIdeal,
    (coneLocalQuotientLength J q).toNat*(coneLinearDegrees q.asIdeal).1) = 4+d 1-5*c' at budget
  rw [budget,← good] at inequality
  exact (Nat.add_le_add (degreeF 0) (degreeF 1)).trans (comparison.trans inequality)

/-- The original (c=1) model has (HJ\ge13) and (J^2\ge4). -/
theorem quadricSingleFixedModel {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2)
    (bad : Set ℂ) (finite : bad.Finite) (fixed : ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = 1) :
    d 0 = 2 ∧ 13 ≤ d 1 ∧ 4 ≤ d 2 := by
  obtain ⟨e,_,right⟩ := quadricLeftBaseBounds D full mixed degree bir excluded
  obtain ⟨p,s,N,L,points,k,ind,_,_,live,rel,_,knz,ratio,actual,spans,minimum⟩ :=
    quadricSingleFixedPencilDegree D full degree bir mixed bad finite fixed
  have upper := quadricAffineTimeDegreeLeMoving D full degree mixed e p ind s N L live rel points k knz
    ratio actual spans bad finite 1 fixed
  exact ⟨e,by omega,right⟩

/-- Every positive fixed contribution gives the first numerical model. -/
theorem quadricFixedModelOrZero {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (excluded : ¬∃ (I : Fin 3 ↪ Fin 5) (P : BiPoly 3), birationalSection D I P 1 2) :
    d 0 = 2 ∧ 4 ≤ d 2 ∧
      (10 ≤ d 1 ∨ ∃ bad : Set ℂ, bad.Finite ∧ ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = 0) := by
  obtain ⟨e,right,bad,c,finite,fixed,_,alternatives⟩ := quadricFixedDegreeAlternatives D full degree bir mixed excluded
  refine ⟨e,right,?_⟩
  rcases alternatives with small | ⟨left,_⟩
  · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · exact Or.inr ⟨bad,finite,fixed⟩
    · obtain ⟨_,left,_⟩ := quadricSingleFixedModel D full degree bir mixed excluded bad finite fixed
      exact Or.inl (le_trans (by decide) left)
  · exact Or.inl left

end
end SquareFreeQuintic
