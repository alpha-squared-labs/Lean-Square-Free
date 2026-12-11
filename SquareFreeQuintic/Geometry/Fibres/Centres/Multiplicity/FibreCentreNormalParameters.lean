/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Ideal.Quotient.Colon
import Mathlib.Tactic

/-! Regularity of the second parameter on a principal section of a normal domain. -/

@[expose] public section
namespace SquareFreeQuintic
open Ideal IsLocalRing
noncomputable section

private theorem heightOfPrincipalAssociatedPrime {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {g : R} (ng : g ≠ 0) {P : Ideal R}
    (ass : IsAssociatedPrime P (R ⧸ Ideal.span {g})) :
    P.height ≤ 1 := by
  let G : Ideal R := Ideal.span {g}
  obtain ⟨prime,u,eq⟩ := isAssociatedPrime_iff.mp ass
  let _ : P.IsPrime := prime
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective u
  have memP (r : R) : r ∈ P ↔ r*c ∈ G := by
    rw [eq]
    exact TauCeti.Ideal.Quotient.mem_colon_singleton_mk
  have gP : g ∈ P := (memP g).mpr (Ideal.mem_span_singleton'.mpr ⟨c,mul_comm ..⟩)
  let K := FractionRing R
  let ι := algebraMap R K
  let inj : Function.Injective ι := IsFractionRing.injective R K
  let x : K := ι c / ι g
  have hng : ι g ≠ 0 := (map_ne_zero_iff ι inj).mpr ng
  have value : x * ι g = ι c := div_mul_cancel₀ _ hng
  have multiply (r : R) (hr : r ∈ P) : ∃ y : R, ι y = x*ι r := by
    obtain ⟨y,e⟩ := Ideal.mem_span_singleton'.mp ((memP r).mp hr)
    refine ⟨y,mul_right_cancel₀ hng ?_⟩
    calc
      ι y * ι g = ι (r*c) := by rw [←map_mul,e]
      _ = ι r * (x*ι g) := by rw [value,map_mul]
      _ = (x*ι r)*ι g := by ring
  by_cases hex : ∃ r ∈ P, ∃ a : R, ι a = x*ι r ∧ a ∉ P
  · obtain ⟨r,hr,a,ha,au⟩ := hex
    let S := Localization.AtPrime P
    let l := algebraMap R S
    let L : Ideal S := Ideal.span {l r}
    have unit : IsUnit (l a) := IsLocalization.map_units S (⟨a,au⟩ : P.primeCompl)
    have generates : P.map l = L := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem l hr)))
      intro b hb
      obtain ⟨d,hd⟩ := multiply b hb
      have relation : b * a = d * r := inj (by rw [map_mul,map_mul,ha,hd]; ring)
      change l b ∈ L
      rw [←L.mul_unit_mem_iff_mem unit,←map_mul,relation,map_mul]
      exact L.mul_mem_left _ (Ideal.mem_span_singleton_self _)
    have max : maximalIdeal S = L :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P S).symm.trans generates
    have principal : (maximalIdeal S).IsPrincipal := max.symm ▸ inferInstanceAs L.IsPrincipal
    have minimal : maximalIdeal S ∈ (maximalIdeal S).minimalPrimes :=
      ⟨⟨inferInstance,le_rfl⟩,fun _ h _ => h.2⟩
    have bound := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ minimal
    rw [←IsLocalization.height_under P.primeCompl,IsLocalization.AtPrime.under_maximalIdeal S P] at bound
    exact bound
  · let q : R →ₗ[R] K := Algebra.linearMap R K
    let N : Submodule R K := Submodule.map q (P : Submodule R R)
    have live : N ≠ ⊥ := by
      intro zero
      have mem : q g ∈ N := by
        change q g ∈ Submodule.map q (P : Submodule R R)
        exact Submodule.mem_map.mpr ⟨g,gP,rfl⟩
      rw [zero] at mem
      exact hng (by simpa only [q,ι,Algebra.linearMap_apply,Submodule.mem_bot] using mem)
    have finite : N.FG := by
      change (Submodule.map q (P : Submodule R R)).FG
      exact (IsNoetherian.noetherian (P : Submodule R R)).map q
    have stable (z : K) (hz : z ∈ N) : x • z ∈ N := by
      change z ∈ Submodule.map q (P : Submodule R R) at hz
      obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨y,hy⟩ := multiply r hr
      have yp : y ∈ P := by
        by_contra no
        exact hex ⟨r,hr,y,hy,no⟩
      change x * q r ∈ Submodule.map q (P : Submodule R R)
      exact Submodule.mem_map.mpr ⟨y,yp,hy⟩
    have int : IsIntegral R x := isIntegral_of_smul_mem_submodule (R := R) N live finite x stable
    obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed R› int
    have cg : y*g = c := inj (by rw [map_mul,show ι y = x from hy,value])
    exact (prime.one_notMem ((memP 1).mpr (by rw [one_mul]; exact Ideal.mem_span_singleton'.mpr ⟨y,cg⟩))).elim

/-- In a Noetherian normal domain a pair is regular if its first entry is
nonzero and all primes containing the pair have height at least two. -/
theorem fibreCentreNormalParameterRegular {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (g f : R) (ng : g ≠ 0)
    (height : ∀ P : Ideal R, P.IsPrime → g ∈ P → f ∈ P → 2 ≤ Ideal.height P) :
    IsSMulRegular R g ∧ IsSMulRegular (R ⧸ Ideal.span {g}) f := by
  refine ⟨IsSMulRegular.of_ne_zero ng, IsSMulRegular.of_right_eq_zero_of_smul ?_⟩
  intro u killed
  by_contra nonzero
  obtain ⟨P,ass,le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R u nonzero
  have fP : f ∈ P := le (Submodule.mem_colon_singleton.mpr (by simpa using killed))
  have gz : g • u = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
    change Ideal.Quotient.mk (Ideal.span ({g} : Set R)) (g*r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨r,mul_comm ..⟩)
  have gP : g ∈ P := le (Submodule.mem_colon_singleton.mpr (by simpa using gz))
  exact (by norm_num : ¬ (2 : ℕ∞) ≤ 1) ((height P ass.isPrime gP fP).trans
    (heightOfPrincipalAssociatedPrime ng ass))

end
end SquareFreeQuintic
