/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePointLocal
public import SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreSectionSupport
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all SquareFreeQuintic.Geometry.Surfaces.Quartic.Projections.QuarticCentreFibre
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PureCuts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Local Euler lengths on the actual quartic left section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

private theorem surfaceChartTranscendence (J : Ideal A₅) [J.IsPrime]
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J = 3)
    (p : Fin 5) (live : X p ∉ J) :
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    S.IsPrime ∧ Algebra.trdeg ℂ (A₄ ⧸ S) = 2 := by
  intro S
  let x := genericPoint J
  have xp : x p ≠ 0 := fun h => live ((aeval_genericPoint_eq_zero_iff J (X p)).mp (by simpa only [aeval_X] using h))
  let E := blockField x
  let b := fibreBoundaryBaseEvaluation x p
  let a (j : Fin 4) := x (p.succAbove j) / x p
  have map : S = RingHom.ker b.toRingHom := fibreCentreConeChartIdeal J hom p xp
  have eval : E.val.comp b = aeval a := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply,aeval_X]
    change E.val (aeval _ (X j)) = _
    rw [aeval_X]
    rfl
  have ker : S = RingHom.ker (aeval (R := ℂ) a).toRingHom := map.trans (by
    rw [←eval]
    exact (RingHom.ker_comp_of_injective b.toRingHom E.val.injective).symm)
  let _ : S.IsPrime := map.symm ▸ RingHom.ker_isPrime b.toRingHom
  have eq : S = fibreCentreCentredIdeal J 0 p := by
    rw [ker]
    simp [fibreCentreCentredIdeal,a,x]
  have dimS : affineDimension S = 2 := eq.symm ▸ (fibreCentreCentredDegree J dim hom 0 p xp).1
  refine ⟨inferInstance,?_⟩
  rw [←hilbert_natDegree_eq_trdeg S _ (coordinateHilbert_eventually S),←affineDimension,dimS]
  norm_num

private theorem liftFirstSectionPrime (J : Ideal A₅)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    {g f : A₅} (hg : g.IsHomogeneous 1) (hf : f.IsHomogeneous 1)
    (p : Fin 5) (z : Fin 4 → ℂ)
    (prime : (J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom).IsPrime)
    (rank : 1 < Algebra.trdeg ℂ (A₄ ⧸ J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom))
    (chart : ((J ⊔ Ideal.span {g}) ⊔ Ideal.span {f}).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom =
      RingHom.ker (aeval (R := ℂ) z).toRingHom) :
    ∃ Q : Ideal A₅, Q.IsPrime ∧ Q ≤ fibreCentreSurfaceIdeal (p.insertNth 1 z) ∧
      J ⊔ Ideal.span {g} ≤ Q ∧ f ∉ Q := by
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let S := J.map δ.toRingHom
  let M := J ⊔ Ideal.span {g}
  let N := M ⊔ Ideal.span {f}
  let P := RingHom.ker (aeval (R := ℂ) z).toRingHom
  let _ : S.IsPrime := prime
  let B := A₄ ⧸ S
  let π := Ideal.Quotient.mkₐ ℂ S
  have chartP : N.map δ.toRingHom = P := chart
  have SP : S ≤ P := chartP ▸ (Ideal.map_mono (show J ≤ N from le_sup_left.trans le_sup_left))
  let ev : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ S (aeval z) (fun F hF => SP hF)
  let m := RingHom.ker ev.toRingHom
  have surj : Function.Surjective ev := fun c => ⟨algebraMap ℂ B c,by simp⟩
  let _ : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom surj
  have inM : Ideal.span {π (δ g)} ≤ m := by
    rw [Ideal.span_singleton_le_iff_mem]
    change δ g ∈ P
    rw [←chartP]
    exact Ideal.mem_map_of_mem δ.toRingHom (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))
  obtain ⟨Q₀,minQ,sub⟩ := Ideal.exists_minimalPrimes_le inM
  let _ : Q₀.IsPrime := minQ.isPrime
  have strict : Q₀ ≠ m := fun eq => (not_le_of_gt rank)
    (trdeg_le_one_of_principal_maximal (K := ℂ) (π (δ g)) m (eq ▸ minQ))
  let U := Q₀.comap π.toRingHom
  let _ : U.IsPrime := Ideal.comap_isPrime _ _
  have up : U ≤ P := fun _ h => sub h
  have uS : S ≤ U := fun F h => show π F ∈ Q₀ from
    (show π F = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h).symm ▸ Q₀.zero_mem
  have ug : δ g ∈ U := minQ.le (Ideal.mem_span_singleton_self (π (δ g)))
  have uf : δ f ∉ U := by
    intro mem
    have contained : P ≤ U := by
      rw [←chartP,show N = (J ⊔ Ideal.span {g}) ⊔ Ideal.span {f} from rfl,
        Ideal.map_sup,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
      exact sup_le (sup_le uS (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ug)))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))
    apply strict (sub.antisymm ?_)
    intro c hc
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective (I := S) c
    exact contained (show F ∈ P from hc)
  let w : Fin 5 → FractionRing (A₄ ⧸ U) := p.insertNth 1 (genericPoint U)
  let Q := fibreCentreSurfaceIdeal w
  have correspondence (F : A₅) (d : ℕ) (hF : F.IsHomogeneous d) : F ∈ Q ↔ δ F ∈ U := by
    rw [fibreCentreSurfaceEquation w F hF]
    change aeval (p.insertNth 1 (genericPoint U)) F = 0 ↔ _
    rw [←TauCeti.aeval_dehomogenize,aeval_genericPoint_eq_zero_iff]
  have jq : J ≤ Q := by
    intro F hF
    apply (componentCriterion w F).mpr
    intro d
    let G := homogeneousComponent d F
    have deg := homogeneousComponent_isHomogeneous d F
    have mem := Ideal.mem_map_of_mem δ.toRingHom (hom F hF d)
    exact (fibreCentreSurfaceEquation w G deg).mp ((correspondence G d deg).mpr (uS mem))
  have qP : Q ≤ fibreCentreSurfaceIdeal (p.insertNth 1 z) := by
    intro F hF
    apply (componentCriterion _ F).mpr
    intro d
    let G := homogeneousComponent d F
    have deg := homogeneousComponent_isHomogeneous d F
    have mem := (correspondence G d deg).mp (fibreCentreSurfaceHomogeneous w F hF d)
    rw [←TauCeti.aeval_dehomogenize]
    exact up mem
  refine ⟨Q,inferInstance,qP,sup_le jq ?_,fun mem => uf ((correspondence f 1 hf).mp mem)⟩
  rw [Ideal.span_singleton_le_iff_mem]
  exact (correspondence g 1 hg).mpr ug

/-- In a proper centre cut of a birational surface triple, the local Euler
degree off the centre is one. The other top primes lie at the centre and
their local Euler degrees sum to the original degree minus one. -/
theorem tripleFibreCentreDegree (J : Ideal A₅) [J.IsPrime]
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J) (dim : affineDimension J = 3)
    (I : Fin 3 ↪ Fin 5) (s : Fin 2 → ℂ) (z : Fin 4 → ℂ) (live : X (I 0) ∉ J)
    (regular : J.colon {tripleFibreHyperplane I s 0} = J)
    (chart : (tripleFibreSection J I s).map (TauCeti.dehomogenize (R := ℂ) (I 0)).toRingHom =
      RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (miss : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ w ∉ zeroLocus ℂ J) :
    let g := tripleFibreHyperplane I s 0
    let f := tripleFibreHyperplane I s 1
    let N := tripleFibreSection J I s
    let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal ((I 0).insertNth 1 z),inferInstance⟩
    conePairLocalEuler J g f P = 1 ∧ ∃ T : Finset (PrimeSpectrum A₅),
      (∀ p, p ∈ T ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1 ∧ X (I 0) ∈ p.asIdeal) ∧
      (∀ p ∈ T, ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧ (∀ i, w (I i) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w) ∧
      (∀ p ∈ T, coneLocalQuotientLength N p ≠ ⊤ ∧
        coneLocalSubquotientLength (J ⊔ Ideal.span {g}) ((J ⊔ Ideal.span {g}).colon {f}) p ≠ ⊤) ∧
      (∑ p ∈ T, (conePairLocalEuler J g f p : ℚ)) = affineDegree J - 1 := by
  classical
  intro g f N P
  let q := I 0
  let M := J ⊔ Ideal.span {g}
  have hg := tripleFibreHyperplaneHomogeneous I s 0
  have hf := tripleFibreHyperplaneHomogeneous I s 1
  have hn := fibreCentreLinearCutHomogeneous M (fibreCentreLinearCutHomogeneous J hom g hg) f hf
  obtain ⟨dimN,NP,loci⟩ := tripleFibreSectionPointCones J hom I s z chart miss
  obtain ⟨prime,rank⟩ := surfaceChartTranscendence J hom dim q live
  obtain ⟨Q,qp,Qsub,Qinc,fo⟩ := liftFirstSectionPrime J hom hg hf q z prime (by rw [rank]; norm_num) chart
  let _ : Q.IsPrime := qp
  have reduced := fibreCentreReducedPointLocalization N hn q z chart
  have outside : conePairLocalEuler J g f P = 1 := coneReducedCutLocalEuler J g f P regular Q Qsub Qinc fo reduced
  have zn : (q.insertNth 1 z : V) ≠ 0 := fun h => one_ne_zero ((Fin.insertNth_apply_same q _ _).symm.trans (congrFun h q))
  have degreeP := fibreCentrePointConeDegree (q.insertNth 1 z) zn
  obtain ⟨U,top,lengths,total⟩ := fibreCentrePairDegree J hom hg hf regular dim dimN
  have pm : P ∈ U := (top P).mpr ⟨NP,degreeP.1⟩
  have px : X q ∉ P.asIdeal := by
    change X q ∉ fibreCentreSurfaceIdeal (q.insertNth 1 z)
    rw [fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ q),aeval_X]
    simp
  let T := U.erase P
  have centre (p : PrimeSpectrum A₅) (hp : p ∈ T) :
      ∃ w : V, w ≠ 0 ∧ w ∈ zeroLocus ℂ J ∧ (∀ i, w (I i) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w := by
    obtain ⟨ne,hu⟩ := mem_erase.mp hp
    obtain ⟨le,dp⟩ := (top p).mp hu
    exact (loci p le dp).resolve_left (fun e => ne (PrimeSpectrum.ext e))
  have allDegree (p : PrimeSpectrum A₅) (hp : p ∈ U) : affineDegree p.asIdeal = 1 := by
    obtain ⟨le,dp⟩ := (top p).mp hp
    rcases loci p le dp with eq|⟨w,nw,_,_,eq⟩
    · exact eq ▸ degreeP.2
    · exact eq ▸ (fibreCentrePointConeDegree w nw).2
  refine ⟨outside,T,fun p => ⟨?_,?_⟩,centre,fun p hp => lengths p (mem_erase.mp hp).2,?_⟩
  · intro hp
    obtain ⟨le,dp⟩ := (top p).mp (mem_erase.mp hp).2
    obtain ⟨w,_,_,zero,eq⟩ := centre p hp
    refine ⟨le,dp,?_⟩
    rw [eq,fibreCentreSurfaceEquation _ _ (isHomogeneous_X ℂ q),aeval_X]
    exact zero 0
  · rintro ⟨le,dp,x⟩
    exact mem_erase.mpr ⟨fun e => px (e ▸ x),(top p).mpr ⟨le,dp⟩⟩
  have sumEq : (∑ p ∈ U, (conePairLocalEuler J g f p : ℚ) * affineDegree p.asIdeal) =
      ∑ p ∈ U, (conePairLocalEuler J g f p : ℚ) := by
    apply sum_congr rfl
    intro p hp
    rw [allDegree p hp,mul_one]
  rw [sumEq,←sum_erase_add U _ pm,outside,Int.cast_one] at total
  change (∑ p ∈ T, (conePairLocalEuler J g f p : ℚ)) = _
  linarith

/-- The centre-locus contribution of a general pair through an actual
quartic double-orbit centre line is three when the line is not contained. -/
theorem quarticLeftCentreDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {e : ℕ → ℕ} (mixed : MixedDegrees D 2 e) (four : e 0 = 4)
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ P, birationalSection D I P 2 1) (I : Fin 3 ↪ Fin 5)
    (miss : ∃ w : V, w ≠ 0 ∧ (∀ i, w (I i) = 0) ∧ ¬ fibreCentreOnProjectedSurface D.a w) :
    ∃ d : MvPolynomial (Fin 2) ℂ, d ≠ 0 ∧ (∃ s : Fin 2 → ℂ, aeval s d ≠ 0) ∧
      ∀ s : Fin 2 → ℂ, aeval s d ≠ 0 →
      let J := fibreCentreSurfaceIdeal D.a
      let g := tripleFibreHyperplane I s 0
      let f := tripleFibreHyperplane I s 1
      let N := tripleFibreSection J I s
      ∃ z : Fin 4 → ℂ,
        let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal ((I 0).insertNth 1 z),inferInstance⟩
        N.map (TauCeti.dehomogenize (R := ℂ) (I 0)).toRingHom = RingHom.ker (aeval (R := ℂ) z).toRingHom ∧
        conePairLocalEuler J g f P = 1 ∧ ∃ T : Finset (PrimeSpectrum A₅),
          (∀ p, p ∈ T ↔ N ≤ p.asIdeal ∧ affineDimension p.asIdeal = 1 ∧ X (I 0) ∈ p.asIdeal) ∧
          (∀ p ∈ T, ∃ w : V, w ≠ 0 ∧ fibreCentreOnProjectedSurface D.a w ∧
            (∀ i, w (I i) = 0) ∧ p.asIdeal = fibreCentreSurfaceIdeal w) ∧
          (∀ p ∈ T, coneLocalQuotientLength N p ≠ ⊤ ∧
            coneLocalSubquotientLength (J ⊔ Ideal.span {g}) ((J ⊔ Ideal.span {g}).colon {f}) p ≠ ⊤) ∧
          (∑ p ∈ T, conePairLocalEuler J g f p) = 3 := by
  let J := fibreCentreSurfaceIdeal D.a
  obtain ⟨d,nd,cut⟩ := quarticLeftOutsideFibre D full mixed rows I
  have degree := (doubleOrbitLeftProjection D full mixed rows).2
  rw [four] at degree
  obtain ⟨dim,deg⟩ := fibreCentreProjectedConeDegree D.a D.normalized.1 4 (by decide) degree
  obtain ⟨w,nw,axes,off⟩ := miss
  have off' := fun h => off ((surfaceConePoints D.a w).mp h)
  have nonempty : ∃ s : Fin 2 → ℂ, aeval s d ≠ 0 := by
    by_contra! all
    apply nd (MvPolynomial.funext fun s => ?_)
    simpa only [aeval_eq_eval,map_zero] using all s
  refine ⟨d,nd,nonempty,fun s ns => ?_⟩
  obtain ⟨z,chart⟩ := cut s ns
  have live : X (I 0) ∉ J := by
    rw [fibreCentreSurfaceEquation D.a _ (isHomogeneous_X ℂ _),aeval_X]
    exact (D.unitCoords (I 0)).1
  let g := tripleFibreHyperplane I s 0
  have ng : g ∉ J := tripleFibreHyperplane_notMem D full I s 0
  have reg : J.colon {g} = J := le_antisymm
    (fun _ h => (fibreCentreSurfacePrime D.a).mem_or_mem (Submodule.mem_colon_singleton.mp h) |>.resolve_right ng) Ideal.le_colon
  obtain ⟨outside,T,top,atCentre,lengths,sum⟩ := tripleFibreCentreDegree J (fibreCentreSurfaceHomogeneous D.a)
    dim I s z live reg chart ⟨w,nw,axes,off'⟩
  refine ⟨z,chart,outside,T,top,?_,lengths,?_⟩
  · intro p hp
    obtain ⟨v,nv,on,zeros,eq⟩ := atCentre p hp
    exact ⟨v,nv,(surfaceConePoints D.a v).mp on,zeros,eq⟩
  · rw [deg] at sum
    norm_num at sum
    exact_mod_cast sum

end
end SquareFreeQuintic
