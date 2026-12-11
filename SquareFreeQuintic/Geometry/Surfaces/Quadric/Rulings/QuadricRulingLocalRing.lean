/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPencilRulingDegree
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! Localize the actual affine function field at one ruling line. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial IsLocalRing
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

/-- The height-one affine local ring of the actual two-parameter function field. -/
structure QuadricAffinePrimeLocalRing {K : Type} [Field K] [Algebra ℂ K]
    (p : Fin 2 → K) (π : A) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [base : Algebra ℂ R]
  [fieldAlgebra : Algebra R K]
  [tower : IsScalarTower ℂ R K]
  [fraction : IsFractionRing R K]
  [dvr : IsDiscreteValuationRing R]
  evaluate : A →ₐ[ℂ] R
  value : ∀ P, algebraMap R K (evaluate P) = aeval p P
  uniformizer : Irreducible (evaluate π)
  atPrime : ∀ P, evaluate P ∈ maximalIdeal R ↔ π ∣ P
  descend : ∀ (n : ℕ) (P : A), evaluate π^n ∣ evaluate P → π^n ∣ P

attribute [instance] QuadricAffinePrimeLocalRing.ring QuadricAffinePrimeLocalRing.domain
  QuadricAffinePrimeLocalRing.base QuadricAffinePrimeLocalRing.fieldAlgebra QuadricAffinePrimeLocalRing.tower
  QuadricAffinePrimeLocalRing.fraction QuadricAffinePrimeLocalRing.dvr

/-- The local ring and residue test of the affine line with coordinate `j`
equal to `a`. The coordinate `i` remains a transcendental parameter. -/
structure QuadricRulingLocalRing {K : Type} [Field K] [Algebra ℂ K]
    (p : Fin 2 → K) (i j : Fin 2) (a : ℂ) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [base : Algebra ℂ R]
  [fieldAlgebra : Algebra R K]
  [tower : IsScalarTower ℂ R K]
  [fraction : IsFractionRing R K]
  [dvr : IsDiscreteValuationRing R]
  evaluate : A →ₐ[ℂ] R
  value : ∀ P, algebraMap R K (evaluate P) = aeval p P
  uniformizer : Irreducible (evaluate (X j-C a))
  atLine : ∀ P, evaluate P ∈ maximalIdeal R ↔ quadricPencilRestrict i a P = 0
  descend : ∀ (n : ℕ) (P : A), evaluate (X j-C a)^n ∣ evaluate P → (X j-C a)^n ∣ P

attribute [instance] QuadricRulingLocalRing.ring QuadricRulingLocalRing.domain QuadricRulingLocalRing.base
  QuadricRulingLocalRing.fieldAlgebra QuadricRulingLocalRing.tower QuadricRulingLocalRing.fraction
  QuadricRulingLocalRing.dvr

private theorem rulingFactorPrime (i j : Fin 2) (apart : j ≠ i) (a : ℂ) : Prime (X j-C a : A) := by
  have nz : (X j - C a : A) ≠ 0 := by
    intro zero
    have dead := congrArg (quadricPencilRestrict j 0) zero
    have v : Polynomial.X-Polynomial.C a = 0 := by simpa [quadricPencilRestrict] using dead
    exact Polynomial.X_sub_C_ne_zero a v
  have eq : Ideal.span ({X j-C a} : Set A) = RingHom.ker (quadricPencilRestrict i a).toRingHom := by
    ext P
    rw [Ideal.mem_span_singleton,RingHom.mem_ker]
    exact (quadricPencilRestrictZero i j apart a P).symm
  apply (Ideal.span_singleton_prime nz).mp
  rw [eq]
  exact RingHom.ker_isPrime (quadricPencilRestrict i a).toRingHom

set_option maxHeartbeats 1300000 in
/-- Localizing at an affine prime factor preserves the divisibility test
by all powers of that factor. -/
theorem quadricAffinePrimeLocalRing {K : Type} [Field K] [Algebra ℂ K] (p : Fin 2 → K)
    (ind : AlgebraicIndependent ℂ p) (gen : IntermediateField.adjoin ℂ (Set.range p) = ⊤)
    (π : A) (prime : Prime π) : Nonempty (QuadricAffinePrimeLocalRing p π) := by
  let f : A →ₐ[ℂ] K := aeval p
  let _ : Algebra A K := f.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let _ : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr ind
  let _ : IsFractionRing A K := IsFractionRing.of_field A K (fun t => by
    have inside : t ∈ IntermediateField.adjoin ℂ (Set.range p) := by rw [gen]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_range_iff ℂ p t).mp inside)
  let P : Ideal A := Ideal.span {π}
  let _ : P.IsPrime := Ideal.isPrime_span_singleton_of_prime prime
  let S := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  let R : Type := S
  let _ : CommRing R := inferInstanceAs (CommRing S)
  let _ : IsDomain R := inferInstanceAs (IsDomain S)
  let _ : IsLocalization.AtPrime R P := Localization.subalgebra.isLocalization_ofField K _ _
  let _ : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  let _ : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R inferInstance
  let _ : Algebra ℂ R := ((algebraMap A R).comp (algebraMap ℂ A)).toAlgebra
  let _ : IsScalarTower ℂ R K := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let t : A →ₐ[ℂ] R := { toRingHom := algebraMap A R, commutes' := fun _ => rfl }
  have value (F : A) : algebraMap R K (t F) = f F := rfl
  have inj : Function.Injective t := fun x y h => ind (by simpa only [value] using congrArg (algebraMap R K) h)
  have atPoint (F : A) : t F ∈ maximalIdeal R ↔ π ∣ F := by
    change algebraMap A R F ∈ maximalIdeal R ↔ _
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R P,show P = Ideal.span {π} from rfl,Ideal.mem_span_singleton]
  have maxEq : maximalIdeal R = Ideal.span {t π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R,
      show P = Ideal.span {π} from rfl,Ideal.map_span,Set.image_singleton]
    rfl
  have live : t π ≠ 0 := (map_ne_zero_iff t inj).mpr prime.ne_zero
  have maxLive : maximalIdeal R ≠ ⊥ := by
    rw [maxEq]
    intro eq
    exact live (Ideal.mem_bot.mp (eq ▸ Ideal.mem_span_singleton_self (t π)))
  have notField : ¬ IsField R := isField_iff_maximalIdeal_eq.not.mpr maxLive
  have principal : (maximalIdeal R).IsPrincipal := by rw [maxEq]; infer_instance
  let _ : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R notField).out 5 1).mp principal
  have uniformizer : Irreducible (t π) := by
    have h : (Ideal.span {t π}).IsPrime := maxEq ▸ (inferInstance : (maximalIdeal R).IsPrime)
    exact ((Ideal.span_singleton_prime live).mp h).irreducible
  refine ⟨{
    R := R
    evaluate := t
    value := value
    uniformizer := uniformizer
    atPrime := atPoint
    descend := ?_ }⟩
  intro n F dvd
  obtain ⟨g,hg⟩ := dvd
  obtain ⟨q,b,rfl⟩ := IsLocalization.exists_mk'_eq (M := P.primeCompl) g
  have cancel : ¬π ∣ (b : A) := fun hd => b.property (Ideal.mem_span_singleton.mpr hd)
  have clear : F*(b:A) = π^n*q := by
    apply inj
    rw [map_mul,map_mul,map_pow,hg,mul_assoc]
    rw [show t (b:A) = algebraMap A R b from rfl,IsLocalization.mk'_spec]
    rfl
  exact (prime.irreducible.isRelPrime_iff_not_dvd.mpr cancel).pow_left.dvd_of_dvd_mul_right ⟨q,clear⟩

/-- On a ruling line the residue test is univariate polynomial restriction. -/
theorem quadricRulingLocalRing {K : Type} [Field K] [Algebra ℂ K] (p : Fin 2 → K)
    (ind : AlgebraicIndependent ℂ p) (gen : IntermediateField.adjoin ℂ (Set.range p) = ⊤)
    (i j : Fin 2) (apart : j ≠ i) (a : ℂ) : Nonempty (QuadricRulingLocalRing p i j a) := by
  obtain ⟨B⟩ := quadricAffinePrimeLocalRing p ind gen _ (rulingFactorPrime i j apart a)
  exact ⟨{
    R := B.R
    evaluate := B.evaluate
    value := B.value
    uniformizer := B.uniformizer
    atLine := fun F => (B.atPrime F).trans (quadricPencilRestrictZero i j apart a F).symm
    descend := B.descend }⟩

/-- The surviving affine coordinate injects its univariate polynomial
ring into the actual residue field of the ruling line. -/
theorem quadricRulingResidueParameter {K : Type} [Field K] [Algebra ℂ K] {p : Fin 2 → K}
    {i j : Fin 2} {a : ℂ} (chart : QuadricRulingLocalRing p i j a) :
    Transcendental ℂ (residue chart.R (chart.evaluate (X i))) := by
  let red := IsScalarTower.toAlgHom ℂ chart.R (ResidueField chart.R)
  apply transcendental_iff.mpr
  intro P dead
  let F := Polynomial.aeval (X i : A) P
  have inside : chart.evaluate F ∈ maximalIdeal chart.R := by
    apply (residue_eq_zero_iff _).mp
    change red (chart.evaluate (Polynomial.aeval (X i : A) P)) = 0
    rw [← Polynomial.aeval_algHom_apply chart.evaluate,← Polynomial.aeval_algHom_apply red]
    exact dead
  have zero := (chart.atLine F).mp inside
  change quadricPencilRestrict i a (Polynomial.aeval (X i : A) P) = 0 at zero
  rwa [← Polynomial.aeval_algHom_apply,show quadricPencilRestrict i a (X i) = Polynomial.X by
    simp [quadricPencilRestrict],Polynomial.aeval_X_left_apply] at zero

end
end SquareFreeQuintic
