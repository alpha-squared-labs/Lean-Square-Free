/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
public import TauCeti.RingTheory.Polynomial.Resultant.BinaryForm
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Binary elimination of a homogeneous cone ideal on a projective line. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₂" => MvPolynomial (Fin 2) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- Restrict a cone equation to the line parametrized by two ambient vectors. -/
def fibreCentreBinaryRestriction (v w : Fin 5 → ℂ) : A₅ →ₐ[ℂ] A₂ :=
  aeval (fun i => C (v i)*X 0 + C (w i)*X 1)

private theorem linearForms (v w : Fin 5 → ℂ) (i : Fin 5) :
    (C (v i)*X 0 + C (w i)*X 1 : A₂).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X ..).add (isHomogeneous_C_mul_X ..)

private theorem restrictionHomogeneous (v w : Fin 5 → ℂ) {F : A₅} {n : ℕ}
    (hF : F.IsHomogeneous n) : (fibreCentreBinaryRestriction v w F).IsHomogeneous n := by
  unfold fibreCentreBinaryRestriction
  exact (one_mul n) ▸ hF.aeval _ (linearForms v w)

/-- Evaluation of a restricted equation at homogeneous binary coordinates. -/
theorem fibreCentreBinaryValue (v w : Fin 5 → ℂ) (z : Fin 2 → ℂ) (F : A₅) :
    aeval z (fibreCentreBinaryRestriction v w F) = aeval (z 0 • v + z 1 • w) F := by
  unfold fibreCentreBinaryRestriction
  rw [comp_aeval_apply]
  apply congrArg (fun y : Fin 5 → ℂ => aeval y F)
  funext i
  simp [mul_comm]

/-- If the line misses the cone away from its origin, a power of each binary
coordinate lifts to an equally graded equation of the original cone ideal. -/
theorem fibreCentreBinaryPowerLift (I : Ideal A₅)
    (hom : ∀ F∈I, ∀ d, homogeneousComponent d F ∈ I) (v w : Fin 5 → ℂ)
    (surj : Function.Surjective (fibreCentreBinaryRestriction v w))
    (miss : ∀ z : Fin 2 → ℂ, (∀ F∈I, aeval (z 0 • v + z 1 • w) F = 0) → z = 0)
    (k : Fin 2) : ∃ d > 0, ∃ F∈I, F.IsHomogeneous d ∧
      fibreCentreBinaryRestriction v w F = X k ^ d := by
  let ρ := fibreCentreBinaryRestriction v w
  let J := I.map ρ.toRingHom
  have rad : X k ∈ J.radical := by
    rw [←vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    have zero := miss z fun F hF => (fibreCentreBinaryValue v w z F).symm.trans
      (hz (ρ F) (Ideal.mem_map_of_mem _ hF))
    simp [zero]
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp rad
  have pow : (X k : A₂)^(n+1) ∈ J := by
    rw [pow_succ, mul_comm]
    exact J.mul_mem_left _ hn
  obtain ⟨F,hF,hpow⟩ := (Ideal.mem_map_iff_of_surjective _ surj).mp pow
  refine ⟨n+1,Nat.zero_lt_succ _,homogeneousComponent (n+1) F,hom F hF _,homogeneousComponent_isHomogeneous ..,?_⟩
  have comp : homogeneousComponent (n+1) (ρ F) = ρ (homogeneousComponent (n+1) F) :=
    weightedHomogeneousComponent_aeval (w := fun _ => (1 : ℕ)) (v := fun _ => (1 : ℕ))
      (linearForms v w) F (n+1)
  rw [←comp,show ρ F = X k^(n+1) from hpow,homogeneousComponent_eq_self (isHomogeneous_X_pow ..)]

/-- A projective line meets the cone precisely when every pair of restricted
positive-degree homogeneous equations has zero binary resultant. Formal degrees
retain the point at infinity even when both affine degrees drop. -/
theorem fibreCentreBinaryIncidenceIff (I : Ideal A₅)
    (hom : ∀ F∈I, ∀ d, homogeneousComponent d F ∈ I) (v w : Fin 5 → ℂ)
    (surj : Function.Surjective (fibreCentreBinaryRestriction v w)) :
    (∃ z : Fin 2 → ℂ, z ≠ 0 ∧ ∀ F∈I, aeval (z 0 • v + z 1 • w) F = 0) ↔
      ∀ m > 0, ∀ n > 0, ∀ F∈I, F.IsHomogeneous m → ∀ G∈I, G.IsHomogeneous n →
        (fibreCentreBinaryRestriction v w F).binaryResultant (fibreCentreBinaryRestriction v w G) m n = 0 := by
  constructor
  · rintro ⟨z,hz,lies⟩ m hm n _ F hF degF G hG degG
    by_contra live
    apply hz
    apply (restrictionHomogeneous v w degF).eq_zero_of_eval_eq_zero_of_binaryResultant_ne_zero
      (restrictionHomogeneous v w degG) (.inl hm.ne') live
    · exact (fibreCentreBinaryValue v w z F).trans (lies F hF)
    · exact (fibreCentreBinaryValue v w z G).trans (lies G hG)
  · intro allZero
    by_contra empty
    have miss (z : Fin 2 → ℂ) (hz : ∀ F∈I, aeval (z 0 • v + z 1 • w) F = 0) : z = (0 : Fin 2 → ℂ) :=
      by_contra fun hn => empty ⟨z,hn,hz⟩
    obtain ⟨m,hm,F,hF,degF,powerF⟩ := fibreCentreBinaryPowerLift I hom v w surj miss 0
    obtain ⟨n,hn,G,hG,degG,powerG⟩ := fibreCentreBinaryPowerLift I hom v w surj miss 1
    have h := allZero m hm n hn F hF degF G hG degG
    rw [powerF,powerG,binaryResultant_X_pow_X_pow] at h
    exact one_ne_zero h

end
end SquareFreeQuintic
