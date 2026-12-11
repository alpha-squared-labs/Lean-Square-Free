/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreClosedMultiplicity
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointChart
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSamuel
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreIntersection
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSpecialization
import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryQuotientChart
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic

/-! Multiplicity and regularity in the dehomogenized chart of a surface section. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

theorem fibreCentreClosedChartIdealInPoint (J : Ideal A₅) (p : Fin 5) (z : Fin 4 → ℂ)
    (on : p.insertNth (1 : ℂ) z ∈ zeroLocus ℂ J) :
    J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro F hF
  change aeval z (TauCeti.dehomogenize p F) = 0
  rw [TauCeti.aeval_dehomogenize]
  exact on F hF

/-- The maximal ideal of the normalized closed point in the chart algebra. -/
def fibreCentreClosedChartPoint (S : Ideal A₄) (z : Fin 4 → ℂ)
    (on : S ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom) : PrimeSpectrum (A₄ ⧸ S) := by
  let Q := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let _ : Q.IsPrime := RingHom.ker_isPrime _
  exact ⟨Q.map (Ideal.Quotient.mk S),Ideal.isPrime_map_quotientMk_of_isPrime on⟩

theorem fibreCentreClosedChartPointMaximal (S : Ideal A₄) (z : Fin 4 → ℂ)
    (on : S ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom) : (fibreCentreClosedChartPoint S z on).asIdeal.IsMaximal := by
  let Q := RingHom.ker (aeval (R := ℂ) z).toRingHom
  have onto : Function.Surjective (aeval (R := ℂ) z) := fun c => ⟨C c, by simp⟩
  let _ : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective (aeval (R := ℂ) z).toRingHom onto
  change (Q.map (Ideal.Quotient.mk S)).IsMaximal
  apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

theorem fibreCentreClosedChartPoint_mk (S : Ideal A₄) (z : Fin 4 → ℂ)
    (on : S ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom) (F : A₄) :
    Ideal.Quotient.mk S F ∈ (fibreCentreClosedChartPoint S z on).asIdeal ↔ aeval z F = 0 := by
  let q := Ideal.Quotient.mk S
  let Q := RingHom.ker (aeval (R := ℂ) z).toRingHom
  change F ∈ (Q.map q).comap q ↔ F ∈ Q
  rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,sup_eq_left.mpr on]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A proper pair through a closed point of an integral surface contributes
at least one, and a contribution of one makes the point regular and normal. -/
theorem fibreCentreClosedChartGenerators (J : Ideal A₅) [J.IsPrime]
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J = 3)
    (p : Fin 5) (z : Fin 4 → ℂ)
    (through : J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (g f : A₅) (hg : g.IsHomogeneous 1) (hf : f.IsHomogeneous 1) (ng : g ∉ J) :
    let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal (p.insertNth 1 z),inferInstance⟩
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let M := fibreCentreClosedChartPoint S z through
    let R := Localization.AtPrime M.asIdeal
    let p' (F : A₅) := algebraMap (A₄ ⧸ S) R (Ideal.Quotient.mk S (TauCeti.dehomogenize p F))
    P.asIdeal ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes →
      1 ≤ conePairLocalEuler J g f P ∧
      (conePairLocalEuler J g f P = 1 → Ideal.span {p' g,p' f} = IsLocalRing.maximalIdeal R ∧
        IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R) := by
  intro P S M R p' minimal
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let A := A₄ ⧸ S
  let q := Ideal.Quotient.mk S
  let Q : PrimeSpectrum A₄ := ⟨RingHom.ker (aeval (R := ℂ) z).toRingHom,RingHom.ker_isPrime _⟩
  let _ : M.asIdeal.IsMaximal := fibreCentreClosedChartPointMaximal S z through
  let _ : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime M.asIdeal))
  let l := algebraMap A R
  let F : Ideal A₅ := Ideal.span {g,f}
  let u := l (q (δ g))
  let v := l (q (δ f))
  let I : Ideal R := Ideal.span {u,v}
  have live : X p ∉ J := by
    intro h
    have value : aeval z (δ (X p)) = 0 := through (Ideal.mem_map_of_mem δ.toRingHom h)
    simp [δ] at value
  obtain ⟨prime,rank⟩ := surfaceChartTranscendence J hom dim p live
  let _ : S.IsPrime := prime
  have le : S ≤ Q.asIdeal := through
  have contract : PrimeSpectrum.comap q M = Q := by
    apply PrimeSpectrum.ext
    change (Q.asIdeal.map q).comap q = Q.asIdeal
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ←RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr le]
  have onto : Function.Surjective (aeval (R := ℂ) z) := fun c => ⟨C c, by simp⟩
  let e : (A ⧸ M.asIdeal) ≃ₐ[ℂ] ℂ :=
    (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ le).trans (Ideal.quotientKerAlgEquivOfSurjective onto)
  have residue : Function.Surjective (algebraMap ℂ (A ⧸ M.asIdeal)) := fun a => ⟨e a,e.injective (e.commutes (e a))⟩
  have u0 : u ≠ 0 := by
    have gin : δ g ∉ S := by
      intro mem
      let x := genericPoint J
      have xp : x p ≠ 0 := fun eq => live ((aeval_genericPoint_eq_zero_iff J (X p)).mp (by simpa using eq))
      change TauCeti.dehomogenize p g ∈ J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom at mem
      rw [fibreCentreConeChartIdeal J hom p xp] at mem
      exact ng ((aeval_genericPoint_eq_zero_iff J g).mp ((fibreCentreChartHomogeneous x p xp g hg).mp mem))
    have inj : Function.Injective l := IsLocalization.injective R M.asIdeal.primeCompl_le_nonZeroDivisors
    exact (map_ne_zero_iff l inj).mpr (fun h => gin (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have mapF : ((F.map δ.toRingHom).map q).map l = I := by
    rw [show F = Ideal.span {g,f} from rfl,Ideal.map_span,Set.image_pair,Ideal.map_span,Set.image_pair,
      Ideal.map_span,Set.image_pair]
    rfl
  have lengths (n : ℕ) : coneLocalQuotientLength (J ⊔ F^n) P = Module.length R (R ⧸ (I ^ n : Ideal R)) := by
    let w : Fin 2 → A₅ := ![g,f]
    have gr := centrePairPowerHomogeneous J hom w (by intro i; fin_cases i <;> assumption) n
    rw [centrePairRange w] at gr
    have chart := fibreCentrePointChartLength p z (J ⊔ F^n) gr
    dsimp only at chart
    rw [Ideal.map_sup,Ideal.map_pow] at chart
    have after := fibreBoundaryQuotientLocalLength q Ideal.Quotient.mk_surjective M ((F.map δ.toRingHom)^n)
    rw [Ideal.mk_ker,contract,Ideal.map_pow] at after
    change _ = Module.length R (R ⧸ (((F.map δ.toRingHom).map q ^ n).map l : Ideal R)) at after
    rw [Ideal.map_pow,mapF] at after
    exact chart.trans after
  obtain ⟨finite,lim⟩ := conePairLocalSamuel J g f P minimal
  have fin (n : ℕ) : Module.length R (R ⧸ (I ^ n : Ideal R)) ≠ ⊤ := by
    rw [←lengths]
    exact finite n
  have inMax : I ≤ IsLocalRing.maximalIdeal R := by
    rw [←IsLocalization.AtPrime.map_eq_maximalIdeal M.asIdeal R,←mapF]
    apply Ideal.map_mono
    change (F.map δ.toRingHom).map q ≤ Q.asIdeal.map q
    apply Ideal.map_mono
    have vanish (a : A₅) (ha : a.IsHomogeneous 1) (inF : a ∈ F) : δ a ∈ Q.asIdeal := by
      change aeval z (δ a) = 0
      rw [TauCeti.aeval_dehomogenize]
      exact (fibreCentreSurfaceEquation (p.insertNth 1 z) a ha).mp (minimal.le (Ideal.mem_sup_right inF))
    rw [show F = Ideal.span {g,f} from rfl,Ideal.map_span,Set.image_pair]
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl|rfl)
    · exact vanish g hg (Ideal.subset_span (by simp))
    · exact vanish f hf (Ideal.subset_span (by simp))
  have finiteOne : Module.length (R ⧸ I) (R ⧸ I) ≠ ⊤ := by
    rw [←Module.length_eq_of_surjective (S := R) Ideal.Quotient.mk_surjective]
    exact (congrArg (fun H : Ideal R => Module.length R (R ⧸ H) ≠ ⊤) (pow_one I)).mp (fin 1)
  let _ : IsArtinianRing (R ⧸ I) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp finiteOne)).2
  obtain ⟨n,hn⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I
  have rad : I.radical = IsLocalRing.maximalIdeal R := by
    refine le_antisymm ((IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr inMax) ?_
    intro a ha
    exact ⟨n, hn (Ideal.pow_mem_pow ha n)⟩
  let c := conePairLocalEuler J g f P
  have nonneg : 0 ≤ c := by
    have h := ge_of_tendsto' lim (fun _ => by positivity)
    exact_mod_cast (show 0 ≤ (c : ℝ) by linarith)
  have cast : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg nonneg
  have llim : Tendsto (fun n : ℕ => ((Module.length R (R ⧸ (I ^ n : Ideal R))).toNat : ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((c.toNat : ℝ)/2)) := by
    rw [cast]
    exact lim.congr fun n => by rw [lengths]
  obtain ⟨pos,regular⟩ := fibreCentreClosedParameterGenerators ℂ A M.asIdeal
    (by change 2 ≤ Algebra.trdeg ℂ (A₄ ⧸ J.map δ.toRingHom); rw [rank]) residue u v c.toNat u0 rad fin llim
  have pos' : (1 : ℤ) ≤ (c.toNat : ℤ) := by exact_mod_cast pos
  rw [Int.toNat_of_nonneg nonneg] at pos'
  refine ⟨pos',?_⟩
  intro one
  exact regular (by change c = 1 at one; simp [one])

/-- A proper pair through a closed point of an integral surface contributes
at least one, and a contribution of one makes the point regular and normal. -/
theorem fibreCentreClosedChartMultiplicity (J : Ideal A₅) [J.IsPrime]
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J = 3)
    (p : Fin 5) (z : Fin 4 → ℂ)
    (through : J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (g f : A₅) (hg : g.IsHomogeneous 1) (hf : f.IsHomogeneous 1) (ng : g ∉ J) :
    let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal (p.insertNth 1 z),inferInstance⟩
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let M := fibreCentreClosedChartPoint S z through
    let R := Localization.AtPrime M.asIdeal
    P.asIdeal ∈ (J ⊔ Ideal.span {g,f}).minimalPrimes →
      1 ≤ conePairLocalEuler J g f P ∧
      (conePairLocalEuler J g f P = 1 → IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R) := by
  intro P S M R minimal
  obtain ⟨pos,one⟩ := fibreCentreClosedChartGenerators J hom dim p z through g f hg hf ng minimal
  exact ⟨pos,fun h => (one h).2⟩

end
end SquareFreeQuintic
