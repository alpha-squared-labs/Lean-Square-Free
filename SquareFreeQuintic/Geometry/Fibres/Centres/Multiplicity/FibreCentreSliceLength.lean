/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreGenericLength
import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic

/-! Local scheme length of the point in the specialized section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter
noncomputable section

/-- The normal coordinates cut out a rational closed point. -/
theorem fibreCentreOriginMaximal (r : ℕ) (K : Type) [Field K] : (fibreCentreOrigin r K).IsMaximal := by
  have eqn : fibreCentreOrigin r K = RingHom.ker constantCoeff := by
    ext f
    change f ∈ idealOfVars (Fin r) K ↔ f.coeff 0 = 0
    rw [←pow_one (idealOfVars (Fin r) K),mem_pow_idealOfVars_iff']
    constructor
    · intro h; exact h 0 (by simp)
    · intro h x hx
      obtain rfl := (Finsupp.degree_eq_zero_iff x).mp (by omega)
      exact h
  rw [eqn]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c,by simp⟩)

/-- The normal origin as an actual closed point of the specialized chart. -/
def fibreCentreOriginPoint (r : ℕ) (K : Type) [Field K] : PrimeSpectrum (MvPolynomial (Fin r) K) :=
  ⟨fibreCentreOrigin r K,(fibreCentreOriginMaximal r K).isPrime⟩

/-- The dimension of a jet quotient at the closed origin is at most the
local length of the full section, including when that length is infinite. -/
theorem fibreCentreJetLocalLength {K : Type} [Field K] [IsAlgClosed K] {r : ℕ}
    (J : Ideal (MvPolynomial (Fin r) K)) (n : ℕ) (pos : 0<n) (through : J≤fibreCentreOrigin r K) :
    (Module.finrank K (MvPolynomial (Fin r) K ⧸ (J ⊔ fibreCentreOrigin r K^n)):ℕ∞) ≤
      coneLocalQuotientLength J (fibreCentreOriginPoint r K) := by
  classical
  let P := fibreCentreOriginPoint r K
  let H := J ⊔ fibreCentreOrigin r K^n
  let q := Ideal.Quotient.mk H
  let B := MvPolynomial (Fin r) K ⧸ H
  let : Module.Finite K B := fibreCentreFiniteJet J n
  have contains : H≤P.asIdeal := sup_le through (Ideal.pow_le_self pos.ne')
  let iso := H.primeSpectrumQuotientOrderIsoZeroLocus
  let v := iso.symm ⟨P,contains⟩
  have back : PrimeSpectrum.comap q v = P := congrArg Subtype.val (iso.apply_symm_apply ⟨P,contains⟩)
  have only (u : PrimeSpectrum B) : u=v := by
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
    have inPrime : H ≤ u.asIdeal.comap q := H.mk_ker.ge.trans (Ideal.ker_le_comap _)
    have origin : fibreCentreOrigin r K ≤ u.asIdeal.comap q :=
      Ideal.IsPrime.le_of_pow_le (le_sup_right.trans inPrime : fibreCentreOrigin r K^n ≤ _)
    have e := (fibreCentreOriginMaximal r K).eq_of_le (PrimeSpectrum.comap q u).isPrime.ne_top origin
    exact e.symm.trans (congrArg PrimeSpectrum.asIdeal back).symm
  obtain ⟨pts,cover,total⟩ := planeIntersectionDegreeSum K B
  have one : pts={v} := by ext u; simp [only u,cover]
  rw [one,Finset.sum_singleton] at total
  have loc := planeLocalizedIdealLength H v
  change coneLocalQuotientLength H (PrimeSpectrum.comap q v)=_ at loc
  rw [back] at loc
  refine (total.trans loc.symm).le.trans ?_
  let g := algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P.asIdeal)
  have le : J.map g ≤ H.map g := Ideal.map_mono le_sup_left
  exact Module.length_le_of_surjective (Submodule.factor le) (Submodule.factor_surjective le)

/-- In a chart with a line parameter and normal coordinates, cutting the
parameter and then imposing an equation through the origin gives local
scheme length at least the line's actual Samuel multiplicity. -/
theorem fibreCentreLineSectionLength {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [IsAlgClosed K] [Algebra R K] {r : ℕ}
    (I : Ideal (MvPolynomial (Fin r) R)) (p : PrimeSpectrum (MvPolynomial (Fin r) R ⧸ I))
    (origin : p.asIdeal.comap (Ideal.Quotient.mk I)=fibreCentreOrigin r R) (m : ℕ)
    (weight : fibreBoundaryLocalSamuelWeight (Localization.AtPrime p.asIdeal) 1 m)
    (L : MvPolynomial (Fin r) K) (through : L∈fibreCentreOrigin r K) :
    (m:ℕ∞) ≤ coneLocalQuotientLength (I.map (MvPolynomial.map (algebraMap R K)) ⊔ Ideal.span {L})
      (fibreCentreOriginPoint r K) := by
  let g := MvPolynomial.map (σ := Fin r) (algebraMap R K)
  have base : I≤fibreCentreOrigin r R := by
    rw [←origin]
    exact I.mk_ker.ge.trans (Ideal.ker_le_comap _)
  have mapped : (fibreCentreOrigin r R).map g = fibreCentreOrigin r K := by
    rw [fibreCentreOrigin,Ideal.map_span,←Set.range_comp]
    simp [g,Function.comp_def,fibreCentreOrigin]
  have meets : I.map g ⊔ Ideal.span {L} ≤ fibreCentreOrigin r K :=
    sup_le ((Ideal.map_mono base).trans_eq mapped) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr through))
  obtain ⟨n,lower,pos⟩ := ((fibreCentreLineSliceMultiplicity (F := FractionRing R) I p origin m weight L through).and
    (eventually_gt_atTop (0:ℕ))).exists
  have jets := fibreCentreJetLocalLength (I.map g ⊔ Ideal.span {L}) n pos meets
  rw [sup_right_comm] at lower
  exact (Nat.cast_le.mpr lower).trans jets

end
end SquareFreeQuintic
