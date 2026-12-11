/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChow
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePivotChart
import all SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBasePowerSum
import Mathlib.Tactic

/-! The zero-dimensional affine plane section and its point factors. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- The restriction of the actual four affine coordinates to the two free
plane coordinates. For affine B and D it parametrizes a two-plane. -/
def fibreCentrePlaneChart (k : Fin 4) (h : Fin 3) (B : A₃) (D : A₂) : A₄ →ₐ[ℂ] A₂ :=
  (fibreCentrePivotSection h D).comp (fibreCentrePivotSection k B)

private theorem origin_section (h : Fin 3) (D : A₂) (through : D∈fibreCentreOrigin 2 ℂ) :
    PrimeSpectrum.comap (fibreCentrePivotSection h D).toRingHom (fibreCentreOriginPoint 2 ℂ) =
      fibreCentreOriginPoint 3 ℂ := by
  apply PrimeSpectrum.ext
  symm
  apply (fibreCentreOriginMaximal 3 ℂ).eq_of_le (PrimeSpectrum.comap _ _).isPrime.ne_top
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change fibreCentrePivotSection h D (X a) ∈ fibreCentreOrigin 2 ℂ
  by_cases eqn : a=h
  · simpa [eqn,section_free] using through
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eqn
    rw [section_normal]; exact Ideal.subset_span ⟨j,rfl⟩

private theorem origin_vanishing : (fibreCentreOriginPoint 2 ℂ).asIdeal =
    (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} : Ideal A₂) := by
  apply (fibreCentreOriginMaximal 2 ℂ).eq_of_le (Ideal.IsMaximal.ne_top inferInstance)
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact (mem_vanishingIdeal_singleton_iff (0 : Fin 2 → ℂ) (X a)).mpr (by simp)

private theorem pointLengthAtOrigin (H : Ideal A₂) :
    coneLocalQuotientLength H (fibreCentreOriginPoint 2 ℂ) = planePointIdealLength 0 H := by
  let p : PrimeSpectrum A₂ := ⟨vanishingIdeal ℂ {(0 : Fin 2 → ℂ)},inferInstance⟩
  have same : fibreCentreOriginPoint 2 ℂ = p := PrimeSpectrum.ext origin_vanishing
  rw [same]
  rfl

/-- The generic line weight gives a lower bound at the distinguished
point in the plane's own affine coordinate ring. -/
theorem fibreCentrePlaneChartLength {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (h : Fin 3) (B : A₃) (D : A₂) (through : D∈fibreCentreOrigin 2 ℂ) :
    (m:ℕ∞) ≤ planePointIdealLength 0 ((RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom).map
      (fibreCentrePlaneChart k h B D).toRingHom) := by
  let I := RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom
  let J := I.map (fibreCentrePivotSection k B).toRingHom
  let ψ := (fibreCentrePivotSection h D).toRingHom
  let L : A₃ := X h - rename h.succAbove D
  obtain ⟨sur,ker⟩ := fibreCentrePivotSectionKernel h D
  have zero : L∈fibreCentreOrigin 3 ℂ := by
    have c := congrArg PrimeSpectrum.asIdeal (origin_section h D through)
    change (fibreCentreOrigin 2 ℂ).comap ψ = fibreCentreOrigin 3 ℂ at c
    rw [←c]
    change fibreCentrePivotSection h D (X h - rename h.succAbove D)∈fibreCentreOrigin 2 ℂ
    rw [map_sub,section_free,section_rename,sub_self]; exact Ideal.zero_mem _
  have lower := fibreCentrePivotPointLength x i k m weight B L zero
  have compare := fibreBoundaryQuotientLocalLength ψ sur (fibreCentreOriginPoint 2 ℂ) J
  rw [origin_section h D through,show RingHom.ker ψ=Ideal.span {L} from ker,sup_comm] at compare
  have total := lower.trans_eq compare
  rw [pointLengthAtOrigin,show J=I.map (fibreCentrePivotSection k B).toRingHom from rfl,Ideal.map_map] at total
  exact total

/-- The finite section's zero-cycle, with its actual local lengths at every
affine point, has degree the dimension of the intersection algebra. -/
theorem fibreCentreAffineCycle {r : ℕ} (I : Ideal (MvPolynomial (Fin r) ℂ)) [Module.Finite ℂ (MvPolynomial (Fin r) ℂ ⧸ I)] :
    ∃ w : (Fin r → ℂ) →₀ ℕ, (∀ z, (w z:ℕ∞) = planePointIdealLength z I) ∧
      ∑ z∈w.support, w z = Module.finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ I) := by
  classical
  obtain ⟨pts,cover,total⟩ := planeAffineIdealPoints I
  let f (z : Fin r → ℂ) := (planePointIdealLength z I).toNat
  have off {z} (hz : z∉pts) := offSupport z (fun h => hz ((cover z).mpr h))
  have inSet (z) (nz : f z ≠ 0) : z∈pts := by
    by_contra hn
    exact nz (by simp [f,off hn])
  let w := Finsupp.onFinset pts f inSet
  have finite (z) : planePointIdealLength z I ≠ ⊤ := by
    by_cases hz : z∈pts
    · have le := single_le_sum_of_canonicallyOrdered (f := fun a => planePointIdealLength a I) hz
      rw [←total] at le
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) le
    · simp [off hz]
  have weights (z) : (w z:ℕ∞)=planePointIdealLength z I := ENat.natCast_toNat (finite z)
  refine ⟨w,weights,?_⟩
  have support : w.support ⊆ pts := fun z hz => inSet z (Finsupp.mem_support_iff.mp hz)
  have sum : ∑ z∈w.support,w z = ∑ z∈pts,w z := sum_subset support (fun z _ hz => Finsupp.notMem_support_iff.mp hz)
  rw [sum]
  apply (Nat.cast_injective (R := ℕ∞))
  simpa only [Nat.cast_sum,weights] using total.symm

/-- The Chow polynomial of the finite plane zero-cycle with specified
weights, in the dual affine chart of the cutting lines. -/
def fibreCentreCycleForm (w : (Fin 2 → ℂ) →₀ ℕ) : MvPolynomial (Fin 3) ℂ :=
  ∏ z∈w.support, fibreCentrePointForm z ^ w z

/-- A finite plane section of the actual branch contains the fixed point
factor to at least the generic coordinate-line weight. -/
theorem fibreCentrePivotCycleFactor {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (i : Fin 5)
    (k : Fin 4) (m : ℕ) (weight : fibreBoundaryPivotWeight x i {a | a ≠ k} 1 m)
    (h : Fin 3) (B : A₃) (D : A₂) (through : D∈fibreCentreOrigin 2 ℂ)
    : let I := (RingHom.ker (fibreBoundaryBaseEvaluation x i).toRingHom).map (fibreCentrePlaneChart k h B D).toRingHom
      Module.Finite ℂ (A₂ ⧸ I) →
      ∃ w : (Fin 2 → ℂ) →₀ ℕ, (∀ z, (w z:ℕ∞)=planePointIdealLength z I) ∧
      ∑ z∈w.support,w z = Module.finrank ℂ (A₂ ⧸ I) ∧
      fibreCentrePointForm 0 ^ m ∣ fibreCentreCycleForm w := by
  classical
  intro I finite
  obtain ⟨w,len,deg⟩ := fibreCentreAffineCycle I
  have lower := fibreCentrePlaneChartLength x i k m weight h B D through
  change (m:ℕ∞) ≤ planePointIdealLength 0 I at lower
  rw [←len] at lower
  have le : m≤w 0 := by exact_mod_cast lower
  refine ⟨w,len,deg,?_⟩
  by_cases hm : m=0
  · simp [hm]
  · have hz : (0 : Fin 2 → ℂ)∈w.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((Nat.pos_of_ne_zero hm).trans_le le))
    exact (pow_dvd_pow _ le).trans (Finset.dvd_prod_of_mem (fun z => fibreCentrePointForm z ^ w z) hz)

end
end SquareFreeQuintic
