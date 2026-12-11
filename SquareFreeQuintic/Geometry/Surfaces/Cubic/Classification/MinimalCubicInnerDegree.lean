/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicJetGrowth
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Tactic

/-! Inner projection from a nonvertex lowers the degree of a surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Module OAI.QuarticPowerFree Filter
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 4) ℂ
local notation "V" => homogeneousSubmodule (Fin 4) ℂ
local notation "m₀" => fibreCentreOrigin 4 ℂ
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev piece (I : Ideal A) (n : ℕ) := (V n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

private theorem directionRank (I D : Ideal A)
    (core : (I.homogeneousCore V).toIdeal≤D) (n : ℕ) :
    finrank ℂ (piece D n)≤finrank ℂ (piece I n) := by
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := q.toLinearMap.domRestrict (V n)
  let g := (Ideal.Quotient.mkₐ ℂ D).toLinearMap.domRestrict (V n)
  have incl : f.ker≤g.ker := by
    intro p hp
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (core
      (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n,p.property⟩ (Ideal.Quotient.eq_zero_iff_mem.mp hp)))
  let _ : Module.Finite ℂ (V n) := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := g.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono incl
  rw [LinearMap.range_domRestrict] at h₁ h₂
  change finrank ℂ (piece I n)+_=_ at h₁
  change finrank ℂ (piece D n)+_=_ at h₂
  omega

private theorem pieceAndJets (I : Ideal A) (n : ℕ) :
    finrank ℂ (piece I n)+finrank ℂ (A ⧸ (I⊔m₀^n))≤fibreCentreHilbert I n := by
  let J := I⊔m₀^n
  let q := Ideal.Quotient.mkₐ ℂ I
  let U := (totalSpace n).map q.toLinearMap
  let f := (Ideal.Quotient.factorₐ ℂ (show I≤J from le_sup_left)).toLinearMap.domRestrict U
  have onto : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_domRestrict,←Submodule.map_comp]
    change (totalSpace n).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap=⊤
    rw [show (totalSpace n : Submodule ℂ A)=restrictTotalDegree (Fin 4) ℂ n by ext; rw [mem_totalSpace,mem_restrictTotalDegree]]
    exact fibreCentreJetSpan I n
  have into : piece I n≤U := Submodule.map_mono (fun p hp => mem_totalSpace.mpr ((mem_homogeneousSubmodule ..).mp hp).totalDegree_le)
  let g := Submodule.inclusion into
  have zero : g.range≤f.ker := by
    rintro _ ⟨⟨_,⟨P,hP,rfl⟩⟩,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_sup_right
    exact homogeneousComponent_eq_self ((mem_homogeneousSubmodule ..).mp hP) ▸ fibreCentreHomogeneousPower P n
  let _ := totalSpace_finite (n := 4) (K := ℂ) n
  let _ : Module.Finite ℂ U := Module.Finite.map _ _
  have ranks := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at ranks
  have lower := Submodule.finrank_mono zero
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective into)] at lower
  change finrank ℂ (A ⧸ (I⊔m₀^n))+finrank ℂ f.ker=finrank ℂ U at ranks
  change _ ≤ finrank ℂ U
  omega

private theorem positiveCoeff (I : Ideal A) (T : Polynomial ℚ) (deg : T.natDegree≤2)
    (c : ℕ) (pos : 0<c) (lower : ∀ n : ℕ,n^2≤2*finrank ℂ (A ⧸ (I⊔m₀^(c*n))))
    (above : ∀ᶠ n : ℕ in atTop,(finrank ℂ (A ⧸ (I⊔m₀^n)):ℚ)≤T.eval (n:ℚ)) :
    0<T.coeff 2 := by
  have step : Tendsto (fun n : ℕ => c*n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n pos) tendsto_id
  have limit := (polynomial_coefficient_limit T 2 deg).comp step
  have bound : (1:ℚ)≤2*(c:ℚ)^2*T.coeff 2 := le_of_tendsto_of_tendsto tendsto_const_nhds (limit.const_mul (2*(c:ℚ)^2)) (by
    filter_upwards [step.eventually above,eventually_gt_atTop (0:ℕ)] with n hn positive
    change (1:ℚ)≤2*(c:ℚ)^2*(T.eval ((c*n:ℕ):ℚ)/((c*n:ℕ):ℚ)^2)
    have lo : (n:ℚ)^2≤2*(finrank ℂ (A ⧸ (I⊔m₀^(c*n))):ℚ) := by exact_mod_cast lower n
    have cn : (c:ℚ)≠0 := by exact_mod_cast pos.ne'
    have nn : (0:ℚ)<n := by exact_mod_cast positive
    push_cast at hn ⊢
    rw [mul_div_assoc',le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (c:ℚ)) (show 0≤2*T.eval ((c:ℚ)*n)-(n:ℚ)^2 by linarith)])
  by_contra! neg
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*(c:ℚ)^2) neg
  linarith

/-- A hypersurface of directions through the centre uses strictly less degree
than the original surface. The jets at the centre supply the strict loss. -/
theorem surfaceInnerDegreeLt (I : Ideal A) [I.IsPrime] (through : I≤ m₀)
    (dim : affineDimension I=2) {e : ℕ} (deg : affineDegree I=e) (F : A) (nz : F≠0)
    (df : 0<F.totalDegree) (hom : F.IsHomogeneous F.totalDegree)
    (contains : (I.homogeneousCore V).toIdeal≤Ideal.span {F}) : F.totalDegree<e := by
  let D := Ideal.span ({F} : Set A)
  let H := coordinateHilbert D
  let P := coordinateHilbert I
  let B := H-Polynomial.taylor (-1) H
  have dD : affineDimension D=3 := affineDimension_hypersurface F nz df
  have eD : affineDegree D=F.totalDegree := affineDegree_hypersurface F nz df
  have hD := (graded D).mpr (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,hom⟩))
  have degreeB : B.natDegree≤2 := hilbert_difference_degree H (-1) 2 dD.le
  have lead : B.coeff 2=(F.totalDegree:ℚ)/2 := by
    rw [affineDegree,dD] at eD
    change _*H.coeff 3=_ at eD
    change (H-Polynomial.taylor (-1) H).coeff 2=_
    rw [hilbert_difference_coeff H 1 2 dD.le]
    norm_num [Nat.factorial] at eD ⊢
    linarith
  have rankEq : ∀ᶠ n : ℕ in atTop,(finrank ℂ (piece D n):ℚ)=B.eval (n:ℚ) := by
    obtain ⟨N,after⟩ := eventually_atTop.mp (coordinateHilbert_eventually D)
    apply eventually_atTop.mpr ⟨N+1,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have inc := fibreCentreGradedIncrement D hD j
    change fibreCentreHilbert D j+finrank ℂ (piece D (j+1))=fibreCentreHilbert D (j+1) at inc
    have eqn : (fibreCentreHilbert D j:ℚ)+(finrank ℂ (piece D (j+1)):ℚ)=fibreCentreHilbert D (j+1) := by exact_mod_cast inc
    change _=(H-Polynomial.taylor (-1) H).eval _
    rw [Polynomial.eval_sub,Polynomial.taylor_eval,Nat.cast_succ,add_neg_cancel_right]
    have h₁ : (fibreCentreHilbert D j:ℚ)=H.eval (j:ℚ) := after j (by omega)
    have h₂ : (fibreCentreHilbert D (j+1):ℚ)=H.eval ((j:ℚ)+1) := by rw [←Nat.cast_succ]; exact after (j+1) (by omega)
    linarith
  obtain ⟨c,pos,lower⟩ := minimalCubicPositiveJets I dim through
  have positive := positiveCoeff I (P-B) ((Polynomial.natDegree_sub_le ..).trans (max_le dim.le degreeB)) c pos lower (by
    filter_upwards [rankEq,coordinateHilbert_eventually I] with n hn hI
    have bound := (Nat.add_le_add_right (directionRank I D contains n) _).trans (pieceAndJets I n)
    have h : (finrank ℂ (piece D n):ℚ)+(finrank ℂ (A ⧸ (I⊔m₀^n)):ℚ)≤fibreCentreHilbert I n := by exact_mod_cast bound
    rw [Polynomial.eval_sub,←hn]
    change (fibreCentreHilbert I n:ℚ)=P.eval _ at hI
    linarith)
  rw [Polynomial.coeff_sub,lead] at positive
  rw [affineDegree,dim] at deg
  change _*P.coeff 2=(e:ℚ) at deg
  norm_num [Nat.factorial] at deg
  have lt : (F.totalDegree:ℚ)<(e:ℚ) := by linarith
  exact_mod_cast lt

/-- The inner projection degree bound for the cubic. -/
theorem minimalCubicInnerDegree (I : Ideal A) [I.IsPrime] (through : I≤ m₀)
    (dim : affineDimension I=2) (deg : affineDegree I=3) (F : A) (nz : F≠0)
    (df : 0<F.totalDegree) (hom : F.IsHomogeneous F.totalDegree)
    (contains : (I.homogeneousCore V).toIdeal≤Ideal.span {F}) : F.totalDegree≤2 :=
  Nat.le_of_lt_succ (surfaceInnerDegreeLt I through dim (e := 3) (by simpa using deg) F nz df hom contains)

/-- The cone of directions from a nonvertex has a nonzero homogeneous
equation of positive degree strictly below the original surface degree. -/
theorem surfaceInnerEquation (I : Ideal A) [I.IsPrime] (through : I≤ m₀)
    (dim : affineDimension I=2) {e : ℕ} (ep : 0<e) (deg : affineDegree I=e)
    (proper : (I.homogeneousCore V).toIdeal<I) :
    ∃ F : A,F∈I ∧ F≠0 ∧ F.IsHomogeneous F.totalDegree ∧ 0<F.totalDegree ∧ F.totalDegree<e := by
  let J := (I.homogeneousCore V).toIdeal
  let _ : J.IsPrime := (inferInstance : I.IsPrime).homogeneousCore
  change J<I at proper
  have nb : J≠⊥ := by
    intro z
    let G := (X (0 : Fin 4) : A)^e
    have hg : G.IsHomogeneous e := isHomogeneous_X_pow ..
    have gn : G≠0 := pow_ne_zero _ (X_ne_zero _)
    have gd := hg.totalDegree gn
    have le : J≤Ideal.span {G} := z ▸ bot_le
    have bad := surfaceInnerDegreeLt I through dim deg G gn (gd.symm ▸ ep) (gd.symm ▸ hg) le
    exact (lt_irrefl e) (gd ▸ bad)
  obtain ⟨f,hf,nf⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr nb)
  obtain ⟨F,irr,van⟩ := exists_irreducible_in_kernel (Ideal.Quotient.mk J) f (by simpa using nf)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  have mem := Ideal.Quotient.eq_zero_iff_mem.mp van
  have pos : 0<F.totalDegree := Nat.pos_of_ne_zero (mt (isUnit_iff_totalDegree_eq_zero irr.ne_zero).mpr irr.not_isUnit)
  let T := Ideal.span ({F} : Set A)
  let _ : T.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have sub : T≤J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)
  have dt : affineDimension T=3 := affineDimension_hypersurface F irr.ne_zero pos
  have le := fibreCentreQuotientDimension sub
  have dj : affineDimension J=3 := by
    by_contra ne
    have eqn : affineDimension J=1+1 := by have := fibreCentreQuotientDimension proper.le; omega
    have impossible := affineDimension_lt_of_lt J I proper eqn
    omega
  have eqn : T=J := prime_same_dimension_eq T J sub dt dj
  have high : homogeneousComponent F.totalDegree F∈T := by
    rw [eqn]
    exact (graded J).mpr (I.homogeneousCore V).isHomogeneous F mem _
  have hn := homogeneousComponent_totalDegree_ne_zero F irr.ne_zero
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp high
  have bn := right_ne_zero_of_mul (hb ▸ hn : F*b≠0)
  have dh := (homogeneousComponent_isHomogeneous F.totalDegree F).totalDegree hn
  rw [hb,totalDegree_mul_of_isDomain irr.ne_zero bn] at dh
  have hhom := (hb ▸ homogeneousComponent_isHomogeneous F.totalDegree F : (F*b).IsHomogeneous F.totalDegree).of_mul_left bn
  exact ⟨F,proper.le mem,irr.ne_zero,hhom,pos,surfaceInnerDegreeLt I through dim deg F irr.ne_zero pos hhom eqn.ge⟩

/-- The cone of directions from a nonvertex of a cubic has a linear or quadratic equation. -/
theorem minimalCubicInnerEquation (I : Ideal A) [I.IsPrime] (through : I≤ m₀)
    (dim : affineDimension I=2) (deg : affineDegree I=3) (proper : (I.homogeneousCore V).toIdeal<I) :
    ∃ F : A,F∈I ∧ F≠0 ∧ F.IsHomogeneous F.totalDegree ∧ 0<F.totalDegree ∧ F.totalDegree≤2 := by
  obtain ⟨F,mem,nz,hom,pos,lt⟩ := surfaceInnerEquation I through dim (e := 3) (by decide) (by simpa using deg) proper
  exact ⟨F,mem,nz,hom,pos,Nat.le_of_lt_succ lt⟩

end
end SquareFreeQuintic
