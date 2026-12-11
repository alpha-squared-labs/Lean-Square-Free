/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSliceLength
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
import Mathlib.Tactic

/-! Actual closed-point jets of a component and existence of their integral multiplicity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter IsLocalRing OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- At a closed origin, the dimension of the truncated affine quotient
is exactly its local length. -/
theorem fibreCentreJetLengthAtOrigin (I : Ideal A₄) (n : ℕ) (pos : 0<n) (through : I≤fibreCentreOrigin 4 ℂ) :
    (Module.finrank ℂ (A₄ ⧸ (I ⊔ fibreCentreOrigin 4 ℂ^n)):ℕ∞)=
      coneLocalQuotientLength (I ⊔ fibreCentreOrigin 4 ℂ^n) (fibreCentreOriginPoint 4 ℂ) := by
  have contains : I ⊔ fibreCentreOrigin 4 ℂ^n ≤ fibreCentreOrigin 4 ℂ := sup_le through (Ideal.pow_le_self pos.ne')
  have low := fibreCentreJetLocalLength _ n pos contains
  rw [sup_assoc,sup_idem] at low
  apply low.antisymm
  have high := fibreCentreGenericJetLength (F := ℂ) 4 I (fibreCentreOriginPoint 4 ℂ) rfl through n pos
  have idMap : MvPolynomial.map (σ := Fin 4) (algebraMap ℂ ℂ)=RingHom.id A₄ := by ext <;> simp
  rw [idMap,Ideal.map_id] at high
  exact high

/-- The jet dimensions of an integral affine surface have an integer
quadratic leading multiplicity at the given origin, including an origin
outside the surface, where all positive truncations have dimension zero. -/
theorem fibreCentreComponentJets (I : Ideal A₄) [I.IsPrime] (dim : affineDimension I=2) :
    ∃ μ : ℕ,Tendsto (fun n : ℕ => (Module.finrank ℂ (A₄ ⧸ (I ⊔ fibreCentreOrigin 4 ℂ^n)):ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((μ:ℝ)/2)) := by
  classical
  let m := fibreCentreOrigin 4 ℂ
  by_cases through : I ≤ m
  · let q := Ideal.Quotient.mk I
    let A := A₄ ⧸ I
    let P := (Ideal.span ((X : Fin 4 → A₄) '' Set.univ)).map q
    have origin : Ideal.span ((X : Fin 4 → A₄) '' Set.univ)=m := by simp [m,fibreCentreOrigin]
    have contain : I≤Ideal.span ((X : Fin 4 → A₄) '' Set.univ) := origin ▸ through
    have pEq : P=m.map q := congrArg (Ideal.map q) origin
    let _ : P.IsPrime := (fibreBoundaryChartStratum I Set.univ contain).1
    let p : PrimeSpectrum A := ⟨P,inferInstance⟩
    let T := Localization.AtPrime P
    let _ : CommRing T := inferInstanceAs (CommRing (Localization.AtPrime P))
    let _ : IsLocalRing T := inferInstanceAs (IsLocalRing (Localization.AtPrime P))
    let u (j : Fin 4) := algebraMap A T (q (X j))
    have gen : maximalIdeal T=Ideal.span (Set.range u) := by
      rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P T]
      change ((Ideal.span ((X : Fin 4 → A₄) '' Set.univ)).map q).map (algebraMap A T)=_
      rw [Set.image_univ]
      rw [Ideal.map_span,Ideal.map_span,←Set.range_comp,←Set.range_comp]
      rfl
    have rank := fibreBoundaryChartConeDimension I Set.univ contain
    have zeroCard : Nat.card {j : Fin 4 // j∉(Set.univ : Set (Fin 4))}=0 := by simp
    dsimp only at rank
    rw [zeroCard,Nat.cast_zero,zero_add] at rank
    have tr : Algebra.trdeg ℂ A=2 := by
      rw [←hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)]
      exact_mod_cast dim
    have size : fibreBoundaryTangentRank T≤(2:ℕ) := by
      change fibreBoundaryTangentRank T≤(2:Cardinal)
      exact rank.trans_eq tr
    obtain ⟨μ,limit⟩ := fibreBoundarySamuelLimit u (fun j => gen ▸ Ideal.subset_span (Set.mem_range_self j)) gen.le 2 size
    refine ⟨μ,?_⟩
    have back : PrimeSpectrum.comap q p=fibreCentreOriginPoint 4 ℂ := by
      apply PrimeSpectrum.ext
      change P.comap q=m
      rw [pEq]
      rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
      change m ⊔ RingHom.ker (Ideal.Quotient.mk I)=m
      rw [I.mk_ker,sup_of_le_left through]
    have lengths (n : ℕ) (hn : 0<n) : (Module.finrank ℂ (A₄ ⧸ (I ⊔ m^n)):ℕ∞)=Module.length T (T ⧸ (maximalIdeal T)^n) := by
      have h := fibreBoundaryQuotientLocalLength q Ideal.Quotient.mk_surjective p (m^n)
      rw [back,I.mk_ker,Ideal.map_pow,←pEq] at h
      rw [fibreCentreJetLengthAtOrigin I n hn through,h]
      change Module.length T (T ⧸ (P^n).map (algebraMap A T))=_
      rw [Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal]
    apply (show Tendsto (fun n : ℕ => ((Module.length T (T ⧸ (maximalIdeal T)^n)).toNat:ℝ)/(n:ℝ)^2) atTop (𝓝 ((μ:ℝ)/2)) by
      simpa using limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [←lengths n hn,ENat.toNat_natCast]
  · have disj : I⊔m=⊤ := by
      by_contra notTop
      exact through (le_sup_left.trans (((fibreCentreOriginMaximal 4 ℂ).eq_of_le notTop le_sup_right).symm.le))
    refine ⟨0,?_⟩
    have zero (n : ℕ) : Module.finrank ℂ (A₄ ⧸ (I ⊔ m^n))=0 := by
      rw [Ideal.sup_pow_eq_top disj]
      exact Module.finrank_zero_of_subsingleton
    simpa only [show ∀ n,Module.finrank ℂ (A₄ ⧸ (I ⊔ fibreCentreOrigin 4 ℂ^n))=0 from zero,Nat.cast_zero,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

end
end SquareFreeQuintic
