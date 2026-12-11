/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceLimitIdeal
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSurfaceChowDegree
import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic

/-! A degree-one component of a pair of cubic-surface quadrics is an actual plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Module Submodule OAI.QuarticPowerFree
noncomputable section
local notation "Poly₅" => MvPolynomial (Fin 5) ℂ
local notation "Lin" => homogeneousSubmodule (Fin 5) ℂ 1
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem linearFunctional (F : Lin) : ∃ f : (Fin 5 → ℂ) →ₗ[ℂ] ℂ,∀ z,f z=eval z F.val := by
  have mem : F.val∈span ℂ (Set.range (X : Fin 5 → Poly₅)) := by rw [←homogeneousSubmodule_one_eq_span_X]; exact F.property
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ..).mp mem
  refine ⟨∑ i,c i • LinearMap.proj i,fun z => ?_⟩
  rw [←hc]
  simp [smul_eq_C_mul]

private theorem primePlane (L M : Lin) (a b : Fin 5 → ℂ)
    (la : eval a L.val=1) (lb : eval b L.val=0) (ma : eval a M.val=0) (mb : eval b M.val=1) :
    (Ideal.span {L.val,M.val}).IsPrime := by
  let J := Ideal.span ({L.val,M.val} : Set Poly₅)
  let g := aeval (R := ℂ) (fun j => X j-C (a j)*L.val-C (b j)*M.val)
  let q := Ideal.Quotient.mkₐ ℂ J
  have project (z : Fin 5 → ℂ) (P : Poly₅) :
      eval z (g P)=eval (z-(eval z L.val) • a-(eval z M.val) • b) P := by
    change aeval z (aeval _ P)=aeval _ P
    rw [comp_aeval_apply]
    apply congrArg (fun u : Fin 5 → ℂ => aeval u P)
    funext j
    simp [Pi.smul_apply,mul_comm]
  have zero (F : Lin) (hl : eval a F.val=1 ∧ eval b F.val=0 ∧ F=L ∨
      eval a F.val=0 ∧ eval b F.val=1 ∧ F=M) : g F.val=0 := by
    obtain ⟨f,eqn⟩ := linearFunctional F
    apply MvPolynomial.funext
    intro z
    rw [project,←eqn,map_sub,map_sub,map_smul,map_smul,eqn,eqn,eqn]
    rcases hl with ⟨ha,hb,rfl⟩|⟨ha,hb,rfl⟩ <;> simp [ha,hb]
  have ker : J≤RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|hm)
    · exact zero L (Or.inl ⟨la,lb,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp hm
      exact zero M (Or.inr ⟨ma,mb,rfl⟩)
  have same : q.comp g=q := by
    apply algHom_ext
    intro j
    have a0 : q L.val=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have b0 : q M.val=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp [g,a0,b0]
  have rev : RingHom.ker g.toRingHom≤J := by
    intro P hP
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q P=0
    rw [←same]
    exact (congrArg q (show g P=0 from hP)).trans (map_zero _)
  change J.IsPrime
  rw [ker.antisymm rev]
  exact RingHom.ker_isPrime g.toRingHom

private theorem planeEquals (I : Ideal Poly₅) [I.IsPrime] (dim : affineDimension I=3)
    (L M : Lin) (a b : Fin 5 → ℂ) (la : eval a L.val=1) (lb : eval b L.val=0)
    (ma : eval a M.val=0) (mb : eval b M.val=1) (lI : L.val∈I) (mI : M.val∈I) :
    I=Ideal.span {L.val,M.val} := by
  let J := Ideal.span ({L.val,M.val} : Set Poly₅)
  let : J.IsPrime := primePlane L M a b la lb ma mb
  have sub : J≤I := Ideal.span_le.mpr (Set.insert_subset lI (Set.singleton_subset_iff.mpr mI))
  have ln : L.val≠0 := fun z => zero_ne_one ((map_zero _).symm.trans (z ▸ la))
  have deg := L.property.totalDegree ln
  have prime := (irreducible_of_totalDegree_eq_one deg (by
    intro t div
    obtain ⟨k,hk⟩ := exists_coeff_ne_zero ln
    exact isUnit_iff_ne_zero.mpr (fun z => hk (zero_dvd_iff.mp (z ▸ div k))))).prime
  let T := Ideal.span ({L.val} : Set Poly₅)
  let : T.IsPrime := (Ideal.span_singleton_prime ln).mpr prime
  have lt : T<J := by
    apply lt_of_le_of_ne (Ideal.span_mono (by simp [Set.singleton_subset_iff]))
    intro eqn
    have bad : M.val∈T := by change M.val∈Ideal.span {L.val}; rw [eqn]; exact Ideal.subset_span (by simp)
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp bad
    have h := congrArg (eval b) hr
    simp [mb,lb] at h
  have four : affineDimension T=4 := affineDimension_hypersurface L.val ln (by omega)
  have upper := affineDimension_lt_of_lt T J lt four
  have lower := fibreCentreQuotientDimension sub
  exact (prime_same_dimension_eq J I sub (by omega : affineDimension J=2+1) dim).symm

/-- The primitive linear Chow form of a degree-one surface cone cuts out a
plane by two independent homogeneous linear forms in its original coordinates. -/
theorem minimalCubicDegreeOnePlane (I : Ideal Poly₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I,∀ n,homogeneousComponent n F∈I) (deg : affineDegree I=1) :
    ∃ L M : Lin,LinearIndependent ℂ ![L,M] ∧ I=Ideal.span {L.val,M.val} := by
  classical
  obtain ⟨P,h,eqn,degree,nz,inc,_⟩ := fibreCentreSurfaceChowDegree I dim hom
  have one : h=1 := by exact_mod_cast eqn.trans deg
  subst h
  have mem : P∈span ℂ (Set.range (X : FibreCentrePluckerIndex → Pl)) := by
    rw [←homogeneousSubmodule_one_eq_span_X]; exact degree
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ..).mp mem
  let B (v w : Fin 5 → ℂ) := eval (fibreCentreMinors v w) P
  have formula (v w) : B v w=∑ s,c s*(v s.val.1*w s.val.2-w s.val.1*v s.val.2) := by
    simp [B,←hc,smul_eq_C_mul,fibreCentreMinors]
  obtain ⟨v,w,nvw⟩ : ∃ v w,B v w≠0 := by
    by_contra! all
    apply nz
    rw [←map_zero fibreCentreBracketMap]
    apply (fibreCentreBracketFrameEq ..).mpr
    exact fun v w => (all v w).trans (map_zero _).symm
  let form (w : Fin 5 → ℂ) : Poly₅ := ∑ s,C (c s)*(X s.val.1*C (w s.val.2)-C (w s.val.1)*X s.val.2)
  have linear (w) : (form w).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    apply IsHomogeneous.C_mul
    rw [mul_comm (X _)]
    exact ((isHomogeneous_X ..).C_mul _).sub ((isHomogeneous_X ..).C_mul _)
  have value (v w) : eval v (form w)=B v w := by simp [form,formula]
  have hit := (fibreCentreIncidenceIdealIff I P).mp (fibreCentreFormInIncidenceIdeal I P degree (by decide) inc)
  have onPlane (w) : form w∈I := by
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
    intro z hz
    exact (value z w).trans (hit z hz w)
  let L : Lin := ⟨form w,linear w⟩
  let M : Lin := ⟨form v,linear v⟩
  have alternating (a) : B a a=0 := by simp [formula]
  have flip : B w v = -B v w := by
    simp only [formula,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let a := (B v w)⁻¹ • v
  let b := (B w v)⁻¹ • w
  have values : eval a L.val=1 ∧ eval b L.val=0 ∧ eval a M.val=0 ∧ eval b M.val=1 := by
    simp only [a,b,L,M,(linear _).eval_smul,pow_one,value,alternating,mul_zero,flip,
      inv_mul_cancel₀ nvw,inv_mul_cancel₀ (neg_ne_zero.mpr nvw),and_self]
  obtain ⟨la,lb,ma,mb⟩ := values
  have ind : LinearIndependent ℂ ![L,M] := by
    apply Fintype.linearIndependent_iff.mpr
    intro d hd j
    have eqn := congrArg Subtype.val hd
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Submodule.coe_add,
      Submodule.coe_smul_of_tower,ZeroMemClass.coe_zero,smul_eq_C_mul] at eqn
    fin_cases j
    · simpa [la,ma] using congrArg (eval a) eqn
    · simpa [lb,mb] using congrArg (eval b) eqn
  exact ⟨L,M,ind,planeEquals I dim L M a b la lb ma mb (onPlane w) (onPlane v)⟩

end
end SquareFreeQuintic
