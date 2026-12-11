/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Tactic

/-! Choosing a hyperplane that is regular in all sufficiently large degrees of the cone. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
variable {r : ℕ}
local notation "A" => MvPolynomial (Fin r) ℂ

/-- Multiplication is injective in all sufficiently high homogeneous degrees. -/
def fibreCentreFilterRegular (I : Ideal A) (x : A) : Prop :=
  ∃ B : ℕ,∀ n,B≤n → ∀ p : A,p.IsHomogeneous n → p*x∈I → p∈I

private theorem regularExtension (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I)
    (f x : A) (d : ℕ) (hf : f.IsHomogeneous d) (right : fibreCentreFilterRegular (I⊔Ideal.span {f}) x)
    (left : fibreCentreFilterRegular (I.colon {f}) x) : fibreCentreFilterRegular I x := by
  obtain ⟨B,reg⟩ := right
  obtain ⟨D,cancel⟩ := left
  refine ⟨max B (D+d),fun n large p hp mem => ?_⟩
  have inJ := reg n (by omega) p hp (Ideal.mem_sup_left mem)
  obtain ⟨a,z,hz,eqn⟩ := Ideal.mem_span_singleton_sup.mp (sup_comm I (Ideal.span {f}) ▸ inJ)
  have eqv := congrArg (homogeneousComponent n) eqn
  rw [map_add,hf.homogeneousComponent_mul_right,ite_eq_left (by omega),homogeneousComponent_eq_self hp] at eqv
  let t := homogeneousComponent (n-d) a
  have remn := hom z hz n
  have rel : t*f+homogeneousComponent n z=p := eqv
  have killed : (t*x)*f∈I := by
    rw [←rel,add_mul] at mem
    rw [mul_right_comm]
    exact (I.add_mem_iff_left (I.mul_mem_right x remn)).mp mem
  have elem := cancel (n-d) (by omega) t (homogeneousComponent_isHomogeneous ..) (Submodule.mem_colon_singleton.mpr killed)
  rw [←rel]; exact I.add_mem (Submodule.mem_colon_singleton.mp elem) remn

/-- A finite set of homogeneous primes, each missing a coordinate, suffices
to choose a filter-regular linear cut. Primes supported at the cone vertex
impose no restriction. -/
theorem fibreCentreFilterRegularPrimes (I : Ideal A) (hom : ∀ f∈I,∀ n,homogeneousComponent n f∈I) :
    ∃ W : List (PrimeSpectrum A),(∀ p∈W,∃ i : Fin r,X i∉p.asIdeal) ∧
      ∀ x : A,(∀ p∈W,x∉p.asIdeal) → fibreCentreFilterRegular I x := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases top : I=⊤
    · subst I; exact ⟨[],by simp,fun _ _ => ⟨0,by simp⟩⟩
    by_cases prime : Ideal.IsPrime I
    · by_cases all : ∀ i : Fin r,X i∈I
      · refine ⟨[],by simp,fun _ _ => ⟨1,fun n hn p hp _ => ?_⟩⟩
        have le : fibreCentreOrigin r ℂ ≤ I := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact all i)
        have mem := fibreCentreHomogeneousPower p n
        rw [homogeneousComponent_eq_self hp] at mem
        exact le ((Ideal.pow_le_self (by omega : n≠0)) mem)
      · push Not at all
        exact ⟨[⟨I,prime⟩],by simpa using all,fun x avoid => ⟨0,fun _ _ _ _ mem =>
          (prime.mem_or_mem mem).resolve_right (avoid ⟨I,prime⟩ (by simp))⟩⟩
    obtain ⟨d,f,hf,ltJ,ltC,hj,hc⟩ := nonprimeSplit I hom top prime
    obtain ⟨V,pv,rv⟩ := ih _ ltJ hj
    obtain ⟨W,pw,rw'⟩ := ih _ ltC hc
    refine ⟨V++W,fun p hp => (List.mem_append.mp hp).elim (pv p) (pw p),fun x avoid => ?_⟩
    exact regularExtension I hom f x d hf (rv x (fun p hp => avoid p (by simp [hp])))
      (rw' x (fun p hp => avoid p (by simp [hp])))

end
end SquareFreeQuintic
