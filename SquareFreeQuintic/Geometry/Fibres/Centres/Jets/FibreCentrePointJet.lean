/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreComponentJets
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreParameterRank
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineLengths
import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic

/-! Finite truncations and specialization of local lengths at a closed affine point. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
local notation "A" => MvPolynomial (Fin 4) ℂ

private theorem pointJetTranslation (z : Fin 4 → ℂ) :
    RingHom.ker (aeval (R := ℂ) z).toRingHom =
      (fibreCentreOrigin 4 ℂ).comap (taylorEquiv z).toRingHom := by
  let Q := fibreCentreOrigin 4 ℂ
  have ker : Q = RingHom.ker (aeval (0 : Fin 4 → ℂ)).toRingHom := by
    have le : Q ≤ RingHom.ker (aeval (0 : Fin 4 → ℂ)).toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      simp [RingHom.mem_ker])
    exact le.antisymm ((fibreCentreOriginMaximal 4 ℂ).eq_of_le (RingHom.ker_isPrime _).ne_top le).ge
  have comp : (aeval (R := ℂ) (0 : Fin 4 → ℂ)).comp (taylorEquiv z).toAlgHom = aeval z := by
    apply algHom_ext
    intro i
    simp [AlgHom.comp_apply]
  rw [show fibreCentreOrigin 4 ℂ = _ from ker,RingHom.comap_ker]
  exact congrArg (fun e : A →ₐ[ℂ] ℂ => RingHom.ker e.toRingHom) comp.symm

/-- The positive jet of the affine scheme at any complex point, with
its original affine equations, has finite dimension and equals the local length. -/
theorem fibreCentrePointJetLength (z : Fin 4 → ℂ) (I : Ideal A) (n : ℕ) (pos : 0<n)
    (through : I ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom) :
    let Q : PrimeSpectrum A := ⟨RingHom.ker (aeval (R := ℂ) z).toRingHom,RingHom.ker_isPrime _⟩
    Module.Finite ℂ (A ⧸ (I ⊔ Q.asIdeal^n)) ∧
      (Module.finrank ℂ (A ⧸ (I ⊔ Q.asIdeal^n)):ℕ∞) = coneLocalQuotientLength (I ⊔ Q.asIdeal^n) Q := by
  intro Q
  let e := taylorEquiv z
  let f := e.toRingHom
  let P := fibreCentreOriginPoint 4 ℂ
  let _ : P.asIdeal.IsPrime := P.isPrime
  let _ : Q.asIdeal.IsPrime := Q.isPrime
  have contract : Q.asIdeal = P.asIdeal.comap f := pointJetTranslation z
  have eq : Q.asIdeal.map f = P.asIdeal := by
    rw [contract,Ideal.map_comap_of_surjective f (show Function.Surjective f from e.surjective)]
  have inOrigin : I.map f ≤ fibreCentreOrigin 4 ℂ := (Ideal.map_mono through).trans_eq eq
  let H := I ⊔ Q.asIdeal^n
  let J := I.map f ⊔ (fibreCentreOrigin 4 ℂ)^n
  have ideals : H.map f = J := by
    change (I ⊔ Q.asIdeal^n).map f = _
    rw [Ideal.map_sup,Ideal.map_pow,eq]
    rfl
  let eqv : (A ⧸ H) ≃ₐ[ℂ] (A ⧸ J) := Ideal.quotientEquivAlg H J e ideals.symm
  let _ : Module.Finite ℂ (A ⧸ J) := fibreCentreFiniteJet (I.map f) n
  refine ⟨Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective,?_⟩
  have bij : Function.Bijective (Localization.localRingHom Q.asIdeal P.asIdeal f contract) :=
    (Localization.localRingEquiv Q.asIdeal P.asIdeal e.toRingEquiv contract).bijective
  have length := localBijectiveLength f Q P contract bij H ⊤
  rw [fullLength,Ideal.map_top,fullLength] at length
  rw [ideals] at length
  rw [show I ⊔ Q.asIdeal^n = H from rfl,eqv.toLinearEquiv.finrank_eq,length]
  exact fibreCentreJetLengthAtOrigin (I.map f) n pos inOrigin

/-- Finite local length is attained in a positive maximal-ideal truncation. -/
theorem fibreCentrePointJetAttainsLength (Q : PrimeSpectrum A) (I : Ideal A)
    (finite : coneLocalQuotientLength I Q ≠ ⊤) :
    ∃ n : ℕ, 0<n ∧ coneLocalQuotientLength (I ⊔ Q.asIdeal^n) Q = coneLocalQuotientLength I Q := by
  let S := Localization.AtPrime Q.asIdeal
  let f := algebraMap A S
  let H := I.map f
  have hfinite : Module.length S (S ⧸ H) ≠ ⊤ := finite
  have len : Module.length (S ⧸ H) (S ⧸ H) ≠ ⊤ := by
    rwa [←Module.length_eq_of_surjective (S := S) Ideal.Quotient.mk_surjective]
  let _ : IsArtinianRing (S ⧸ H) := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp len)).2
  obtain ⟨n,hn⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient H
  refine ⟨n+1,by omega,?_⟩
  change Module.length S (S ⧸ (I ⊔ Q.asIdeal^(n+1)).map f) = Module.length S (S ⧸ H)
  have eq : (Q.asIdeal^(n+1)).map f ≤ H := by
    rw [Ideal.map_pow,IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn
  rw [Ideal.map_sup,sup_eq_left.mpr eq]

/-- Polynomial parameter powers in a fixed affine jet have generically
no greater local length than at any particular specialization. -/
theorem fibreCentrePointJetRankOpen (z : Fin 4 → ℂ) (I : Ideal A) {r : ℕ}
    (g : Fin 2 → MvPolynomial (Fin r) A) (s₀ : Fin r → ℂ) (n k : ℕ) (pos : 0<k)
    (through : ∀ s : Fin r → ℂ, I ⊔ (Ideal.span (Set.range fun j => eval (algebraMap ℂ A ∘ s) (g j)))^n ≤
      RingHom.ker (aeval (R := ℂ) z).toRingHom) :
    let Q : PrimeSpectrum A := ⟨RingHom.ker (aeval (R := ℂ) z).toRingHom,RingHom.ker_isPrime _⟩
    let H (s : Fin r → ℂ) := I ⊔ (Ideal.span (Set.range fun j => eval (algebraMap ℂ A ∘ s) (g j)))^n
    ∃ d : MvPolynomial (Fin r) ℂ, aeval s₀ d ≠ 0 ∧ ∀ s : Fin r → ℂ, aeval s d ≠ 0 →
      coneLocalQuotientLength (H s ⊔ Q.asIdeal^k) Q ≤ coneLocalQuotientLength (H s₀ ⊔ Q.asIdeal^k) Q := by
  intro Q H
  let L := I ⊔ Q.asIdeal^k
  let B := A ⧸ L
  let _ : Module.Finite ℂ B := (fibreCentrePointJetLength z I k pos (le_sup_left.trans (through s₀))).1
  let q := Ideal.Quotient.mkₐ ℂ L
  let G (j : Fin 2) := MvPolynomial.map q.toRingHom (g j)
  let K (s : Fin r → ℂ) := (Ideal.span (Set.range fun j => eval (algebraMap ℂ A ∘ s) (g j)))^n
  let U (s : Fin r → ℂ) := (Ideal.span (Set.range fun j => eval (algebraMap ℂ B ∘ s) (G j)))^n
  have images (s : Fin r → ℂ) : U s = (K s).map q.toRingHom := by
    have value (j : Fin 2) : eval (algebraMap ℂ B ∘ s) (G j) = q (eval (algebraMap ℂ A ∘ s) (g j)) := by
      rw [show G j = MvPolynomial.map q.toRingHom (g j) from rfl,MvPolynomial.eval_map]
      change _ = q.toRingHom (eval (algebraMap ℂ A ∘ s) (g j))
      rw [MvPolynomial.eval₂_comp]
      congr 1
    simp only [U,K,Ideal.map_pow,Ideal.map_span,←Set.range_comp,value]
    rfl
  have length (s : Fin r → ℂ) : coneLocalQuotientLength (H s ⊔ Q.asIdeal^k) Q = (Module.finrank ℂ (B ⧸ U s):ℕ∞) := by
    rw [←(fibreCentrePointJetLength z (H s) k pos (through s)).2,images]
    congr 1
    have eq : H s ⊔ Q.asIdeal^k = L ⊔ K s := sup_right_comm ..
    rw [eq]
    exact (DoubleQuot.quotQuotEquivQuotSupₐ ℂ L (K s)).toLinearEquiv.finrank_eq.symm
  obtain ⟨d,nz,cmp⟩ := fibreCentreParameterPowerRankOpen G s₀ n
  refine ⟨d,nz,fun s ns => ?_⟩
  rw [length,length]
  exact Nat.cast_le.mpr (cmp s ns)

end
end SquareFreeQuintic
