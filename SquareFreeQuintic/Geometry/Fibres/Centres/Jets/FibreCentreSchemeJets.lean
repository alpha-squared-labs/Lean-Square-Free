/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreJetFactors
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreSchemeMultiplicityBound
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Incidence.FibreBoundaryConeDimension
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryPivotComparison
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreDegreeCycle
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreEffectiveCycle
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertRay

/-! Jets of the scheme itself in the affine chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset Module OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- Substitute the chosen pivot by one and translate the remaining ratios
by the coordinates of the centre. -/
def fibreCentreSchemeChartMap (o : Fin 5 → ℂ) (i : Fin 5) : A₅ →ₐ[ℂ] A₄ :=
  (taylor (fun j => o (i.succAbove j)/o i)).comp (TauCeti.dehomogenize i)

private theorem centreChartSurjective (o : Fin 5 → ℂ) (i : Fin 5) :
    Function.Surjective (fibreCentreSchemeChartMap o i) := by
  let c (j : Fin 4) := o (i.succAbove j)/o i
  intro P
  refine ⟨rename i.succAbove (taylor (-c) P), ?_⟩
  change taylor c (TauCeti.dehomogenize i (rename i.succAbove (taylor (-c) P))) = P
  simp [taylor_taylor]

/-- Dehomogenize all equations of a homogeneous scheme and translate the
chosen centre to the origin of the pivot chart. -/
def fibreCentreSchemeChartIdeal (I : Ideal A₅) (o : Fin 5 → ℂ) (i : Fin 5) : Ideal A₄ :=
  I.map (fibreCentreSchemeChartMap o i).toRingHom

/-- Dimension of the quotient by all scheme equations and by terms of
total order at least n in the centred affine coordinates. -/
def fibreCentreSchemeJetRank (I : Ideal A₅) (o : Fin 5 → ℂ) (i : Fin 5) (n : ℕ) : ℕ :=
  finrank ℂ (A₄ ⧸ (fibreCentreSchemeChartIdeal I o i ⊔ fibreCentreOrigin 4 ℂ ^ n))

/-- On an integral component with a live pivot the scheme chart is the
centred generic-point kernel used to compute its multiplicity. -/
theorem fibreCentreSchemeChartPrime (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I) (o : Fin 5 → ℂ) (i : Fin 5)
    (live : genericPoint I i ≠ 0) :
    fibreCentreSchemeChartIdeal I o i = fibreCentreCentredIdeal I o i := by
  let x := genericPoint I
  let L := FractionRing (A₅ ⧸ I)
  let c (j : Fin 4) := o (i.succAbove j)/o i
  let g : A₄ →ₐ[ℂ] L := aeval (fun j => x (i.succAbove j)/x i - algebraMap ℂ L (c j))
  have eval : g.comp (taylor c) = aeval (R := ℂ) (fun j => x (i.succAbove j)/x i) := by
    apply algHom_ext
    intro j
    simp [g,taylor_X]
  have onto : Function.Surjective (taylor c) := fun P => ⟨taylor (-c) P, by simp [taylor_taylor]⟩
  change I.map ((taylor c).toRingHom.comp (TauCeti.dehomogenize i).toRingHom) = RingHom.ker g.toRingHom
  rw [← Ideal.map_map, fibreCentreConeChartIdeal I hom i live, pivotEvaluationKernel, ← eval]
  change (RingHom.ker (g.toRingHom.comp (taylor c).toRingHom)).map (taylor c).toRingHom = RingHom.ker g.toRingHom
  rw [←RingHom.comap_ker]
  exact Ideal.map_comap_of_surjective (taylor c).toRingHom onto _

private theorem chartTop (I : Ideal A₅) [I.IsPrime] (o : Fin 5 → ℂ) (i : Fin 5)
    (dead : genericPoint I i = 0) : fibreCentreSchemeChartIdeal I o i = ⊤ := by
  have mem : X i ∈ I := (aeval_genericPoint_eq_zero_iff I (X i)).mp (by simpa using dead)
  have z := Ideal.mem_map_of_mem (fibreCentreSchemeChartMap o i).toRingHom mem
  apply (fibreCentreSchemeChartIdeal I o i).eq_top_of_isUnit_mem (x := 1) ?_ isUnit_one
  simpa [fibreCentreSchemeChartIdeal, fibreCentreSchemeChartMap] using z

private theorem missedCentre (I : Ideal A₅) [I.IsPrime] (o : Fin 5 → ℂ) (i j : Fin 5)
    (oi : o i ≠ 0) (oj : o j ≠ 0) (dead : genericPoint I i = 0) (live : genericPoint I j ≠ 0) :
    fibreCentreCentredIdeal I o j ⊔ fibreCentreOrigin 4 ℂ = ⊤ := by
  have diff : i ≠ j := fun eq => live (eq ▸ dead)
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq diff
  have mem : X k + C (o i/o j) ∈ fibreCentreCentredIdeal I o j := by
    change (aeval (R := ℂ) (fun a => genericPoint I (j.succAbove a)/genericPoint I j -
      algebraMap ℂ _ (o (j.succAbove a)/o j))) (X k + C (o i/o j)) = 0
    simp [hk,dead]
  let L := fibreCentreCentredIdeal I o j ⊔ fibreCentreOrigin 4 ℂ
  have x : X k ∈ L := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self k))
  have const : C (o i/o j) ∈ L := by
    simpa only [add_sub_cancel_left] using L.sub_mem (Ideal.mem_sup_left mem) x
  exact L.eq_top_of_isUnit_mem const ((isUnit_iff_ne_zero.mpr (div_ne_zero oi oj)).map C)

private theorem chartJetsLow (I : Ideal A₅) [I.IsPrime]
    (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I) (dim : affineDimension I ≤ 2)
    (o : Fin 5 → ℂ) (i : Fin 5) :
    Tendsto (fun n : ℕ => (fibreCentreSchemeJetRank I o i n : ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
  let J := fibreCentreSchemeChartIdeal I o i
  by_cases live : genericPoint I i ≠ 0
  · let φ := fibreCentreSchemeChartMap o i
    have chart : J = fibreCentreCentredIdeal I o i := fibreCentreSchemeChartPrime I hom o i live
    let _ : J.IsPrime := chart.symm ▸ RingHom.ker_isPrime _
    let q := Ideal.Quotient.mkₐ ℂ J
    let g := Ideal.Quotient.liftₐ I (q.comp φ)
      (fun P h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ.toRingHom h))
    have onto : Function.Surjective g := by
      intro y
      obtain ⟨P,rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective q) y
      obtain ⟨F,rfl⟩ := centreChartSurjective o i P
      exact ⟨Ideal.Quotient.mk I F,rfl⟩
    let t := Ideal.Quotient.mk I (X i - 1)
    have nz : t ≠ 0 := by
      intro zero
      have atOrigin := originOnCone I hom (X i - 1) (Ideal.Quotient.eq_zero_iff_mem.mp zero)
      simp at atOrigin
    have vanish : g t = 0 := by
      change q (φ (X i - 1)) = 0
      simp [φ,fibreCentreSchemeChartMap]
    have src : Algebra.trdeg ℂ (A₅ ⧸ I) ≤ (1:Cardinal)+1 := by
      rw [←hilbert_natDegree_eq_trdeg _ _ (coordinateHilbert_eventually I)]
      exact_mod_cast dim
    have dst := specializationRank g onto t nz vanish 1 src
    rw [←hilbert_natDegree_eq_trdeg _ _ (coordinateHilbert_eventually J)] at dst
    have dimJ : affineDimension J ≤ 1 := by exact_mod_cast dst
    have pol := polynomial_coefficient_limit (coordinateHilbert J) 2 (dimJ.trans (by decide))
    have small : affineDimension J < 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show (coordinateHilbert J).natDegree < 2 from small)] at pol
    have lim : Tendsto (fun n : ℕ => (fibreCentreHilbert J n:ℚ)/(n:ℚ)^2) atTop (𝓝 0) :=
      pol.congr' ((coordinateHilbert_eventually J).mono fun _ h => by rw [←h]; rfl)
    have cont := Rat.isUniformEmbedding_coe_real.isUniformInducing.uniformContinuous.continuous
    have limR : Tendsto (fun n : ℕ => (fibreCentreHilbert J n:ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using cont.continuousAt.tendsto.comp lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limR
    · exact Eventually.of_forall fun _ => by positivity
    · apply Eventually.of_forall
      intro n
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      change (finrank ℂ (A₄ ⧸ (J ⊔ fibreCentreOrigin 4 ℂ^n)):ℝ) ≤ fibreCentreHilbert J n
      rw [←fibreCentreJetRank J n]
      exact_mod_cast quotient_hilbert_le J _ le_sup_left n
  · have zero (n : ℕ) : fibreCentreSchemeJetRank I o i n = 0 := by
      simp [fibreCentreSchemeJetRank,chartTop I o i (not_ne_iff.mp live),finrank_zero_of_subsingleton]
    simpa only [zero,Nat.cast_zero,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

private theorem cycleJetsAtPivot {κ : Type} [Fintype κ] {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (Z : FibreCentreSurfaceCycle κ Q) (positive : ∀ a, 0 < Z.weight a)
    (degree : ∀ a, affineDegree (Z.ideal a) = (Z.degree a:ℚ)) (o : Fin 5 → ℂ)
    (unit : ∀ i, o i ≠ 0) (i : Fin 5) :
    ∃ (μ : κ → ℕ) (mo : ℕ), fibreCentreCycleMultiplicity Z o mo ∧ (∑ a, Z.weight a * μ a) = mo ∧
      ∀ a, Tendsto (fun n : ℕ => (fibreCentreSchemeJetRank (Z.ideal a) o i n:ℝ)/(n:ℝ)^2)
        atTop (𝓝 ((μ a:ℝ)/2)) := by
  classical
  let _ : ∀ a, (Z.ideal a).IsPrime := Z.prime
  let pivot (a : κ) := if genericPoint (Z.ideal a) i ≠ 0 then i else (liveCoordinate _ (Z.dimension a)).choose
  have live (a : κ) : genericPoint (Z.ideal a) (pivot a) ≠ 0 := by
    dsimp only [pivot]
    split_ifs with hi
    · exact hi
    · exact (liveCoordinate _ (Z.dimension a)).choose_spec
  let J (a : κ) := fibreCentreCentredIdeal (Z.ideal a) o (pivot a)
  have chart (a : κ) := fibreCentreCentredDegree (Z.ideal a) (Z.dimension a) (Z.homogeneous a) o (pivot a) (live a)
  let _ : ∀ a, (J a).IsPrime := fun _ => RingHom.ker_isPrime _
  choose μ jets using fun a => fibreCentreComponentJets (J a) (chart a).1
  let m := ∑ a, Z.weight a * μ a
  refine ⟨μ,m,⟨pivot,fun a => (μ a:ℝ),positive,live,fun a => ⟨(chart a).1,(chart a).2.trans (degree a),jets a⟩,?_⟩,rfl,?_⟩
  · simp [m]
  intro a
  apply (jets a).congr'
  apply Eventually.of_forall
  intro n
  by_cases hi : genericPoint (Z.ideal a) i ≠ 0
  · have pin : pivot a = i := ite_eq_left hi
    have eqn : J a = fibreCentreSchemeChartIdeal (Z.ideal a) o i := by
      dsimp only [J]
      rw [pin, fibreCentreSchemeChartPrime _ (Z.homogeneous a) _ _ hi]
    rw [eqn]
    rfl
  · have zi := not_ne_iff.mp hi
    have disj := missedCentre (Z.ideal a) o i (pivot a) (unit i) (unit (pivot a)) zi (live a)
    have jtop : J a ⊔ fibreCentreOrigin 4 ℂ^n = ⊤ := Ideal.sup_pow_eq_top disj
    simp [fibreCentreSchemeJetRank, chartTop (Z.ideal a) o i zi, jtop, finrank_zero_of_subsingleton]

/-- The multiplicity of the actual fundamental cycle bounds the
quadratic jet coefficient of the full scheme in the chosen chart.
The same pivot is used for every equation in the finite truncations. -/
theorem fibreCentreSchemeJetUpper (I : Ideal A₅) (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I)
    (dim : affineDimension I = 3) {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    (T : Finset (PrimeSpectrum A₅)) (Z : FibreCentreSurfaceCycle T Q)
    (top : ∀ p, p ∈ T ↔ I ≤ p.asIdeal ∧ affineDimension p.asIdeal = 3)
    (ideal : ∀ p : T, Z.ideal p = p.val.asIdeal)
    (weight : ∀ p : T, (Z.weight p:ℕ∞) = coneLocalQuotientLength I p.val)
    (positive : ∀ p : T, 0 < Z.weight p) (degree : ∀ p : T, affineDegree (Z.ideal p) = (Z.degree p:ℚ))
    (o : Fin 5 → ℂ) (unit : ∀ j, o j ≠ 0) (i : Fin 5) :
    ∃ mo : ℕ, fibreCentreCycleMultiplicity Z o mo ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (fibreCentreSchemeJetRank I o i n:ℝ) ≤ ((mo:ℝ)/2+ε)*(n:ℝ)^2 := by
  classical
  obtain ⟨L,hL,lens,ranks⟩ := fibreCentreHomogeneousJetFactors I hom
  obtain ⟨μ,mo,multiplicity,total,term⟩ := cycleJetsAtPivot Z positive degree o unit i
  have counts (p : T) : L.count p.val = Z.weight p := by
    obtain ⟨inI,dp⟩ := (top p.val).mp p.property
    have h := (lens p.val).trans (countLength L (fun q hq => (hL q hq).1) p.val (topMinimal dim inI dp))
    exact_mod_cast h.symm.trans (weight p).symm
  have cover : T ⊆ L.toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr (List.count_pos_iff.mp ?_)
    exact (counts ⟨p,hp⟩).symm ▸ positive ⟨p,hp⟩
  let a (p : PrimeSpectrum A₅) : ℝ := if hp : p ∈ T then (μ ⟨p,hp⟩:ℝ)/2 else 0
  have each (p : PrimeSpectrum A₅) (hp : p ∈ L.toFinset) :
      Tendsto (fun n : ℕ => (fibreCentreSchemeJetRank p.asIdeal o i n:ℝ)/(n:ℝ)^2) atTop (𝓝 (a p)) := by
    by_cases inside : p ∈ T
    · have eqn := ideal ⟨p,inside⟩
      simpa only [eqn,a,dite_eq_left inside] using term ⟨p,inside⟩
    · obtain ⟨le,phom⟩ := hL p (List.mem_toFinset.mp hp)
      have bound := (fibreCentreQuotientDimension le).trans dim.le
      have ne : affineDimension p.asIdeal ≠ 3 := fun eq => inside ((top p).mpr ⟨le,eq⟩)
      let _ : p.asIdeal.IsPrime := p.isPrime
      simpa only [a,dite_eq_right inside] using chartJetsLow p.asIdeal phom (by omega) o i
  have counted : (∑ p ∈ L.toFinset, (L.count p:ℝ)*a p) = (mo:ℝ)/2 := by
    rw [←Finset.sum_subset cover (fun p _ hp => by simp [a,hp]), ←Finset.sum_attach T]
    have eqn (p : T) : (L.count p.val:ℝ)*a p.val = ((Z.weight p * μ p:ℕ):ℝ)/2 := by
      simp only [a,dite_eq_left p.property,counts p,Nat.cast_mul,mul_div_assoc]
    calc
      _ = ∑ p : T, ((Z.weight p * μ p:ℕ):ℝ)/2 := sum_congr rfl (fun p _ => eqn p)
      _ = _ := by rw [←Finset.sum_div,←Nat.cast_sum,total]
  have converges : Tendsto (fun n : ℕ => ((L.map fun p => fibreCentreSchemeJetRank p.asIdeal o i n).sum:ℝ)/(n:ℝ)^2)
      atTop (𝓝 ((mo:ℝ)/2)) := by
    rw [←counted]
    refine (tendsto_finsetSum L.toFinset (fun p hp => (each p hp).const_mul (L.count p:ℝ))).congr' ?_
    apply Eventually.of_forall
    intro n
    change (∑ p ∈ L.toFinset, (L.count p:ℝ)*((fibreCentreSchemeJetRank p.asIdeal o i n:ℝ)/(n:ℝ)^2)) = _
    symm
    change ((L.map fun p => fibreCentreSchemeJetRank p.asIdeal o i n).sum:ℝ)/(n:ℝ)^2 = _
    rw [Finset.sum_list_map_count, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_id,mul_div_assoc]
  refine ⟨mo,multiplicity,fun ε ep => ?_⟩
  filter_upwards [converges.eventually (gt_mem_nhds (lt_add_of_pos_right ((mo:ℝ)/2) ep)),eventually_gt_atTop (0:ℕ)] with n near np
  have pos : 0 < (n:ℝ)^2 := by positivity
  have finite : Module.Finite ℂ (A₄ ⧸ fibreCentreOrigin 4 ℂ^n) := by
    have eq : (⊥ : Ideal A₄) ⊔ fibreCentreOrigin 4 ℂ^n = fibreCentreOrigin 4 ℂ^n := bot_sup_eq _
    rw [←eq]
    exact fibreCentreFiniteJet (⊥ : Ideal A₄) n
  have bound : fibreCentreSchemeJetRank I o i n ≤ (L.map fun p => fibreCentreSchemeJetRank p.asIdeal o i n).sum :=
    ranks (fibreCentreSchemeChartMap o i).toRingHom _ finite
  exact (Nat.cast_le.mpr bound).trans ((div_lt_iff₀ pos).mp near).le

/-- The strict centre bound controls the actual affine jet ranks
in any coordinate chart through an all-nonzero centre. -/
theorem fibreCentreLimitJetUpper {I : Ideal A₅} {Q : MvPolynomial FibreCentrePluckerIndex ℂ}
    {e : ℕ} {m : Fin 5 → Fin 2 → ℕ} (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I)
    (dim : affineDimension I = 3) (bound : fibreCentreSchemeCentreBound I Q e m)
    (o : Fin 5 → ℂ) (unit : ∀ j, o j ≠ 0) (i : Fin 5) :
    ∃ mo : ℕ, mo ≤ e ∧ (e < ∑ j, ∑ a, m a j → mo ≤ e-1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (fibreCentreSchemeJetRank I o i n:ℝ) ≤ ((mo:ℝ)/2+ε)*(n:ℝ)^2 := by
  obtain ⟨T,Z,top,data,_,rates⟩ := bound
  obtain ⟨mo,cycle,upper⟩ := fibreCentreSchemeJetUpper I hom dim T Z top (fun p => (data p).1)
    (fun p => (data p).2.1) (fun p => (data p).2.2.1)
    (fun p => by rw [(data p).1]; exact (data p).2.2.2.symm) o unit i
  obtain ⟨size,strict⟩ := (rates o unit).2 mo cycle
  exact ⟨mo,size,strict,upper⟩

end
end SquareFreeQuintic
