/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedConeDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Tactic

/-! Homogeneous point ideals and sections supported on finitely many projective points. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset Filter Module
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

theorem fibreCentreConePointIdeal (H : Ideal A₅) (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H)
    (z : V) : H ≤ fibreCentreSurfaceIdeal z ↔ z ∈ zeroLocus ℂ H := by
  constructor
  · intro le P hp
    change aeval z P = 0
    rw [←sum_homogeneousComponent P,map_sum]
    exact sum_eq_zero fun n _ => (componentCriterion z P).mp (le hp) n
  · intro point P hp
    exact (componentCriterion z P).mpr fun n => point _ (hom P hp n)

theorem fibreCentreScaleConePoint (H : Ideal A₅) (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H)
    {z : V} (point : z ∈ zeroLocus ℂ H) (t : ℂ) : t • z ∈ zeroLocus ℂ H := by
  intro P hp
  change aeval (t • z) P = 0
  rw [←sum_homogeneousComponent P,map_sum]
  apply sum_eq_zero
  intro n _
  rw [(homogeneousComponent_isHomogeneous n P).aeval_smul_of_algebra,point _ (hom P hp n),smul_zero]

/-- The cone over a nonzero projective point is a line of degree one. -/
theorem fibreCentrePointConeDegree (z : V) (nz : z ≠ 0) :
    affineDimension (fibreCentreSurfaceIdeal z) = 1 ∧ affineDegree (fibreCentreSurfaceIdeal z) = 1 := by
  let H := fibreCentreSurfaceIdeal z
  obtain ⟨i,hi⟩ : ∃ i,z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have one : (1 : Submodule ℂ ℂ) = ⊤ := by ext c; simp
  have span : Submodule.span ℂ (Set.range z) = 1 := by
    rw [one,Submodule.eq_top_iff']
    intro c
    have hc := Submodule.smul_mem (Submodule.span ℂ (Set.range z)) (c / z i)
      (Submodule.subset_span (Set.mem_range_self i))
    simpa only [smul_eq_mul,div_mul_cancel₀ c hi] using hc
  have piece (n : ℕ) : biHilbert z (fun _ => 1) n 0 = 1 := by
    rw [biHilbert,biMonomialSpanPowers,span,one_pow,pow_zero,mul_one,one,finrank_top,Module.finrank_self]
  have hilbert (n : ℕ) : fibreCentreHilbert H n = n + fibreCentreHilbert H 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := fibreCentreGradedIncrement H (fibreCentreSurfaceHomogeneous z) n
      dsimp only at step
      rw [fibreCentreConeBlockHilbert z,piece,ih] at step
      omega
  have eq : coordinateHilbert H = Polynomial.X + Polynomial.C (fibreCentreHilbert H 0 : ℚ) := by
    apply polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [coordinateHilbert_eventually H] with n hn
    rw [←hn]
    change (fibreCentreHilbert H n : ℚ) = _
    rw [hilbert,Nat.cast_add,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have dH : affineDimension H = 1 := by rw [affineDimension,eq,Polynomial.natDegree_X_add_C]
  change affineDimension H = 1 ∧ affineDegree H = 1
  exact ⟨dH,by simp [affineDegree,dH,eq]⟩

private theorem rayInPrime (H : Ideal A₅) (T : Finset V)
    (cover : ∀ w ∈ zeroLocus ℂ H, ∃ z ∈ T, ∃ t : ℂ, w = t • z)
    (P : Ideal A₅) [P.IsPrime] (le : H ≤ P) : ∃ z ∈ T, fibreCentreSurfaceIdeal z ≤ P := by
  classical
  by_contra! none
  have bad (z : V) (hz : z ∈ T) : ∃ F ∈ fibreCentreSurfaceIdeal z, F ∉ P := by
    by_contra! h
    exact none z hz h
  let Z := {z // z ∈ T}
  choose F mem out using fun z : Z => bad z z.property
  have van (w : V) (hw : w ∈ zeroLocus ℂ P) : aeval w (∏ z : Z,F z) = 0 := by
    obtain ⟨z,hz,t,rfl⟩ := cover w (zeroLocus_anti_mono le hw)
    let Z₀ : Z := ⟨z,hz⟩
    have point := (fibreCentreConePointIdeal (fibreCentreSurfaceIdeal z) (fibreCentreSurfaceHomogeneous z) z).mp le_rfl
    have scaled := fibreCentreScaleConePoint (fibreCentreSurfaceIdeal z) (fibreCentreSurfaceHomogeneous z) point t
    rw [map_prod]
    exact Finset.prod_eq_zero (mem_univ Z₀) (scaled _ (mem Z₀))
  have inside : (∏ z : Z,F z) ∈ P := by
    rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact van
  obtain ⟨z,_,hz⟩ := Ideal.IsPrime.prod_mem_iff.mp inside
  exact out z hz

/-- A homogeneous cut supported on a nonempty finite union of point cones
has dimension one, and its top primes are precisely those point cones. -/
theorem fibreCentreSectionPointCones (H : Ideal A₅) (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H)
    (T : Finset V) (ne : T.Nonempty) (points : ∀ z ∈ T, z ≠ 0 ∧ z ∈ zeroLocus ℂ H)
    (cover : ∀ w ∈ zeroLocus ℂ H, ∃ z ∈ T, ∃ t : ℂ, w = t • z) :
    affineDimension H = 1 ∧ ∀ p : PrimeSpectrum A₅,
      (H ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1) ↔ ∃ z ∈ T, p.asIdeal = fibreCentreSurfaceIdeal z := by
  have le (z : V) (hz : z ∈ T) : H ≤ fibreCentreSurfaceIdeal z :=
    (fibreCentreConePointIdeal H hom z).mpr (points z hz).2
  have dim (z : V) (hz : z ∈ T) : affineDimension (fibreCentreSurfaceIdeal z) = 1 :=
    (fibreCentrePointConeDegree z (points z hz).1).1
  obtain ⟨z,hz⟩ := ne
  have lower : 1 ≤ affineDimension H := (dim z hz) ▸ fibreCentreQuotientDimension (le z hz)
  have upper (p : PrimeSpectrum A₅) (hp : H ≤ p.asIdeal) : affineDimension p.asIdeal ≤ 1 := by
    obtain ⟨w,hw,sub⟩ := rayInPrime H T cover p.asIdeal hp
    exact (fibreCentreQuotientDimension sub).trans (dim w hw).le
  have dH : affineDimension H = 1 := by
    apply le_antisymm _ lower
    by_contra! big
    obtain ⟨L,incl,coeff,_⟩ := fibreCentreHomogeneousPrimeFactors H hom
    have lead := coeff (affineDimension H) le_rfl
    have all (p : PrimeSpectrum A₅) (hp : p ∈ L) : (coordinateHilbert p.asIdeal).coeff (affineDimension H) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((upper p (incl p hp).1).trans_lt big)
    rw [List.map_congr_left all] at lead
    have zeros : (L.map (fun _ => (0 : ℚ))).sum = 0 := by simp
    rw [zeros] at lead
    rw [affineDimension,Polynomial.coeff_natDegree] at lead
    have eqn := Polynomial.leadingCoeff_eq_zero.mp lead
    simp [affineDimension,eqn] at big
  refine ⟨dH,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨contains,dp⟩
    obtain ⟨w,hw,sub⟩ := rayInPrime H T cover p.asIdeal contains
    exact ⟨w,hw,(prime_same_dimension_eq _ _ sub (dim w hw) dp).symm⟩
  · rintro ⟨w,hw,eqn⟩
    exact ⟨eqn ▸ le w hw,eqn ▸ dim w hw⟩

end
end SquareFreeQuintic
