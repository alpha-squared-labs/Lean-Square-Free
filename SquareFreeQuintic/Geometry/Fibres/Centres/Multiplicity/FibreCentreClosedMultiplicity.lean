/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreMultiplicityOne
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreAffineNormalization
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreNormalParameters
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.PureCuts
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.Integral
import Mathlib.Tactic

/-! Multiplicity at a closed point of an integral affine surface. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Ideal IsLocalRing
open scoped Topology
noncomputable section

private theorem closedPointHeight (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (rank : 2 ≤ Algebra.trdeg k A) : (2 : ℕ∞) ≤ m.height := by
  obtain ⟨d,hd,ht⟩ := OAI.QuarticPowerFree.finite_type_trdeg_le_maximal_height (K := k) m
  rw [hd] at rank
  have lower : 2 ≤ d := by exact_mod_cast rank
  exact (show (2 : ℕ∞) ≤ (d : ℕ∞) by exact_mod_cast lower).trans ht

set_option synthInstance.maxHeartbeats 160000 in
/-- On the normalized local ring of a closed affine point of dimension at
least two, a primary pair with nonzero first parameter is regular. -/
theorem fibreCentreClosedNormalizationParameters (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (R K : Type) [CommRing R] [IsLocalRing R] [IsDomain R] [Algebra A R] [IsLocalization.AtPrime R m]
    [Field K] [Algebra A K] [Algebra R K] [IsScalarTower A R K] [IsFractionRing A K] [IsFractionRing R K]
    (rank : 2 ≤ Algebra.trdeg k A) (g f : R) (ng : g ≠ 0)
    (rad : (Ideal.span {g,f}).radical = maximalIdeal R) :
    let B := integralClosure R K
    Module.Finite R B ∧ IsIntegrallyClosed B ∧ IsSMulRegular B (algebraMap R B g) ∧
      IsSMulRegular (B ⧸ Ideal.span {algebraMap R B g}) (algebraMap R B f) := by
  intro B
  let C := integralClosure A K
  let _ : Module.Finite A C := fibreCentreAffineNormalizationFinite k A K
  let _ : Module.Finite R B := TauCeti.finite_integralClosure_of_isLocalization m.primeCompl R K
  let _ : Algebra C B := TauCeti.integralClosureMapAlgebra A K R K
  let _ : IsScalarTower C B K := TauCeti.isScalarTower_integralClosureMapAlgebra_right A K R K
  let _ : IsLocalization (Algebra.algebraMapSubmonoid C m.primeCompl) B :=
    TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure (Rₘ := R) (L := K) (S := C) (Sₘ := B)
  let _ : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let _ : IsNoetherianRing R := IsLocalization.isNoetherianRing m.primeCompl R inferInstance
  let _ : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  let _ : Algebra k C := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
  let _ : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  refine ⟨inferInstance,inferInstance,?_⟩
  have live : algebraMap R B g ≠ 0 := by
    intro eq
    have zero : algebraMap R K g = 0 := congrArg Subtype.val eq
    exact (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ng zero
  apply fibreCentreNormalParameterRegular _ _ live
  intro P hp hg hf
  let _ : P.IsPrime := hp
  let Q := P.under C
  let _ : Q.IsPrime := Ideal.IsPrime.comap _
  have contain : Ideal.span {g,f} ≤ P.under R :=
    Ideal.span_le.mpr (by rintro _ (rfl|rfl); exacts [hg,hf])
  have pm : P.under R = maximalIdeal R := by
    have prime : (P.under R).IsPrime := Ideal.IsPrime.comap _
    have sub := prime.radical_le_iff.mpr contain
    rw [rad] at sub
    exact (le_maximalIdeal prime.ne_top).antisymm sub
  have same : (algebraMap C B).comp (algebraMap A C) = (algebraMap R B).comp (algebraMap A R) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change algebraMap B K (algebraMap C B (algebraMap A C a)) =
      algebraMap B K (algebraMap R B (algebraMap A R a))
    simp only [←IsScalarTower.algebraMap_apply]
  have contraction : Q.under A = m := by
    change (P.comap (algebraMap C B)).comap (algebraMap A C) = m
    rw [Ideal.comap_comap,same,←Ideal.comap_comap]
    change (P.under R).under A = m
    rw [pm,IsLocalization.AtPrime.under_maximalIdeal R m]
  let _ : Q.LiesOver m := ⟨contraction.symm⟩
  let _ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q m
  have inj : Function.Injective (algebraMap A C) := fun a b eq =>
    IsFractionRing.injective A K (congrArg Subtype.val eq)
  have large := rank.trans (trdeg_le_of_injective (IsScalarTower.toAlgHom k A C) inj)
  rw [←IsLocalization.height_under (Algebra.algebraMapSubmonoid C m.primeCompl) P]
  exact closedPointHeight k C Q large

set_option synthInstance.maxHeartbeats 160000 in
/-- A proper two-parameter cut at a closed point of a finite type integral
surface has positive multiplicity. Multiplicity one makes the original
closed-point local ring regular of dimension two and normal. -/
theorem fibreCentreClosedParameterGenerators (k A : Type) [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (rank : 2 ≤ Algebra.trdeg k A)
    (residue : Function.Surjective (algebraMap k (A ⧸ m))) :
    let R := Localization.AtPrime m
    ∀ (g f : R) (e : ℕ), g ≠ 0 → (Ideal.span {g,f}).radical = maximalIdeal R →
      (∀ n : ℕ, Module.length R (R ⧸ ((Ideal.span {g,f})^n : Ideal R)) ≠ ⊤) →
      Tendsto (fun n : ℕ => ((Module.length R (R ⧸ ((Ideal.span {g,f})^n : Ideal R))).toNat : ℝ)/(n:ℝ)^2)
        atTop (𝓝 ((e:ℝ)/2)) →
      1 ≤ e ∧ (e = 1 → (Ideal.span {g,f} = maximalIdeal R) ∧
        IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R) := by
  intro R g f e ng rad finite lim
  let _ : IsDomain R := IsLocalization.isDomain_of_local_atPrime (inferInstance : m.IsPrime)
  let K := FractionRing A
  let ι := Localization.mapToFractionRing K m.primeCompl R m.primeCompl_le_nonZeroDivisors
  let _ : Algebra R K := ι.toRingHom.toAlgebra
  let _ : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun a => (ι.commutes a).symm)
  let _ : IsFractionRing R K := IsFractionRing.isFractionRing_of_isLocalization m.primeCompl R K
    m.primeCompl_le_nonZeroDivisors
  let B := integralClosure R K
  let I : Ideal R := Ideal.span {g,f}
  obtain ⟨fin,norm,hg,hf⟩ := fibreCentreClosedNormalizationParameters k A m R K rank g f ng rad
  let _ : Module.Finite R B := fin
  let _ : IsIntegrallyClosed B := norm
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have inj : Function.Injective (algebraMap R B) := fun x y eq =>
    IsFractionRing.injective R K (congrArg Subtype.val eq)
  obtain ⟨P,hp,pmax⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (maximalIdeal R)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le)
  have sub : I.map (algebraMap R B) ≤ P := by
    apply Ideal.map_le_iff_le_comap.mpr
    change I ≤ P.under R
    exact I.le_radical.trans (rad.trans pmax.symm).le
  let _ : Nontrivial (B ⧸ I.map (algebraMap R B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hp.ne_top sub)
  have bound := fibreCentreBirationalRegularPairBound B g f e hg hf finite lim
  have pos : (1 : ℕ∞) ≤ (e : ℕ∞) :=
    (Order.one_le_iff_pos.mpr (Module.length_pos (R := B) (M := B ⧸ I.map (algebraMap R B)))).trans bound
  refine ⟨by exact_mod_cast pos,?_⟩
  intro he
  subst e
  have closed : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) := by
    change Function.Surjective (algebraMap k m.ResidueField)
    rw [IsScalarTower.algebraMap_eq k (A ⧸ m) m.ResidueField]
    exact m.bijective_algebraMap_quotient_residueField.surjective.comp residue
  obtain ⟨max,onto⟩ := fibreCentreBirationalMultiplicityOne B g f rad closed hg hf finite
    (by simpa only [Nat.cast_one] using lim)
  have lower : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R]
    exact WithBot.coe_le_coe.mpr (closedPointHeight k A m rank)
  have generators : (maximalIdeal R).spanFinrank ≤ 2 := by
    rw [←max]
    have two : ({g,f} : Set R).encard ≤ 2 := by
      simpa only [Set.encard_singleton,show (1 : ℕ∞) + 1 = 2 by decide] using Set.encard_insert_le ({f} : Set R) g
    exact_mod_cast (Submodule.spanFinrank_span_le_encard ({g,f} : Set R)).trans two
  have gen : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ 2 :=
    WithBot.coe_le_coe.mpr (show ((maximalIdeal R).spanFinrank : ℕ∞) ≤ 2 by exact_mod_cast generators)
  have regular : IsRegularLocalRing R := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (gen.trans lower)
  have upper : ringKrullDim R ≤ 2 := regular.spanFinrank_maximalIdeal ▸ gen
  exact ⟨max,regular,upper.antisymm lower,(IsIntegrallyClosed.of_equiv
    (RingEquiv.ofBijective (algebraMap R B) ⟨inj,onto⟩).symm)⟩

/-- A closed point of positive section multiplicity is regular and
normal of dimension two when the multiplicity is one. -/
theorem fibreCentreClosedParameterMultiplicity (k A : Type) [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    (rank : 2 ≤ Algebra.trdeg k A)
    (residue : Function.Surjective (algebraMap k (A ⧸ m))) :
    let R := Localization.AtPrime m
    ∀ (g f : R) (e : ℕ), g ≠ 0 → (Ideal.span {g,f}).radical = maximalIdeal R →
      (∀ n : ℕ, Module.length R (R ⧸ ((Ideal.span {g,f})^n : Ideal R)) ≠ ⊤) →
      Tendsto (fun n : ℕ => ((Module.length R (R ⧸ ((Ideal.span {g,f})^n : Ideal R))).toNat : ℝ)/(n:ℝ)^2)
        atTop (𝓝 ((e:ℝ)/2)) →
      1 ≤ e ∧ (e = 1 → IsRegularLocalRing R ∧ ringKrullDim R = 2 ∧ IsIntegrallyClosed R) := by
  intro R g f e ng rad finite lim
  obtain ⟨pos,one⟩ := fibreCentreClosedParameterGenerators k A m rank residue g f e ng rad finite lim
  exact ⟨pos,fun h => (one h).2⟩

end
end SquareFreeQuintic
