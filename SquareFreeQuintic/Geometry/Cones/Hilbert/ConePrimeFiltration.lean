/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePieces
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Algebra.Order.Monoid.Prod
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Localization.Colon
import Mathlib.Tactic

/-! Prime factors of a bihomogeneous quotient and their generic lengths. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Length of the quotient by the given ideal after localization at a prime. -/
def coneLocalQuotientLength {R : Type*} [CommRing R] (I : Ideal R) (p : PrimeSpectrum R) : ℕ∞ :=
  let S := Localization.AtPrime p.asIdeal
  Module.length S (S ⧸ I.map (algebraMap R S))

private theorem localLengthCut {R : Type*} [CommRing R] (I : Ideal R) (f : R) (p : PrimeSpectrum R) :
    coneLocalQuotientLength I p = coneLocalQuotientLength (I ⊔ Ideal.span {f}) p +
      coneLocalQuotientLength (I.colon {f}) p := by
  let S := Localization.AtPrime p.asIdeal
  let g := algebraMap R S
  let J := I.map g
  have colon : (I.colon {f}).map g = J.colon {g f} := by
    rw [← Ideal.colon_span, IsLocalization.map_colon p.asIdeal.primeCompl S I _ (Submodule.fg_span_singleton f),
      Ideal.map_span,Set.image_singleton,Ideal.colon_span]
  have eqn := Module.length_eq_add_of_exact (TauCeti.ColonQuotient.mulColon S J (g f))
    (Ideal.Quotient.factorₐ S (show J ≤ J ⊔ Ideal.span {g f} from le_sup_left)).toLinearMap
    (TauCeti.ColonQuotient.mulColon_injective S J (g f)) (Ideal.Quotient.factor_surjective (show J ≤ J ⊔ Ideal.span {g f} from le_sup_left))
    (TauCeti.ColonQuotient.exact_mulColon_factorₐ S J (g f))
  change Module.length S (S ⧸ J) = Module.length S (S ⧸ (I ⊔ Ideal.span {f}).map g) +
    Module.length S (S ⧸ (I.colon {f}).map g)
  rw [colon,Ideal.map_sup,Ideal.map_span,Set.image_singleton,add_comm]
  exact eqn

private theorem homogeneousWitness {h : ℕ} {I : Ideal (BiPoly h)} (hom : I.IsHomogeneous (coneDegreeSpace h))
    (proper : I ≠ ⊤) (np : ¬ I.IsPrime) :
    ∃ (u : ℤ × ℤ) (f g : BiPoly h), f ∈ coneDegreeSpace h u ∧ f ∉ I ∧ g ∉ I ∧ g*f ∈ I := by
  classical
  let A : (ℤ ×ₗ ℤ) → Submodule ℂ (BiPoly h) := fun d => coneDegreeSpace h (ofLex d)
  let _ : GradedAlgebra A := MvPolynomial.weightedGradedAlgebra (R := ℂ) coneBlockWeight
  have ha : I.IsHomogeneous A := hom
  by_contra! bad
  apply np (ha.isPrime_of_homogeneous_mem_or_mem proper ?_)
  rintro x y ⟨u,hx⟩ _ prod
  by_cases mem : x ∈ I
  · exact Or.inl mem
  · exact Or.inr (by_contra fun hy => bad (ofLex u) x y hx mem hy (mul_comm x y ▸ prod))

private theorem colonHomogeneous {h : ℕ} {I : Ideal (BiPoly h)} (hom : I.IsHomogeneous (coneDegreeSpace h))
    {u : ℤ × ℤ} {f : BiPoly h} (hf : f ∈ coneDegreeSpace h u) :
    (I.colon {f}).IsHomogeneous (coneDegreeSpace h) := by
  intro d x hx
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hx ⊢
  rw [← DirectSum.coe_decompose_mul_add_of_right_mem (coneDegreeSpace h) (a := x) (i := d) hf]
  exact hom (d+u) hx

/-- One list of shifted homogeneous prime quotients simultaneously computes every
bigraded Hilbert piece and the local lengths at every prime of the original ring. -/
theorem conePrimeFiltration {h : ℕ} (I : Ideal (BiPoly h)) (hom : I.IsHomogeneous (coneDegreeSpace h)) :
    ∃ L : List (Ideal (BiPoly h) × (ℤ × ℤ)),
      (∀ t ∈ L, I ≤ t.1 ∧ t.1.IsPrime ∧ t.1.IsHomogeneous (coneDegreeSpace h)) ∧
      (∀ d, conePieceDimension I d = (L.map (fun t => conePieceDimension t.1 (d-t.2))).sum) ∧
      ∀ p, coneLocalQuotientLength I p = (L.map (fun t => coneLocalQuotientLength t.1 p)).sum := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases top : I=⊤
    · subst I
      refine ⟨[],by simp,fun d => ?_,fun p => ?_⟩
      · simp [conePieceDimension,Module.finrank_zero_of_subsingleton]
      · simp [coneLocalQuotientLength,Ideal.map_top,Module.length_eq_zero]
    by_cases prime : Ideal.IsPrime I
    · exact ⟨[(I,0)],by simpa only [List.mem_singleton,forall_eq] using (And.intro (le_refl I) (And.intro prime hom)),by simp,by simp⟩
    obtain ⟨u,f,g,hf,nf,ng,prod⟩ := homogeneousWitness hom top prime
    let J := I ⊔ Ideal.span {f}
    let C := I.colon {f}
    have ltJ : I < J := lt_of_le_of_ne le_sup_left (fun eqn => nf (eqn ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
    have ltC : I < C := lt_of_le_of_ne Ideal.le_colon (fun eqn => ng (eqn ▸ Submodule.mem_colon_singleton.mpr prod))
    obtain ⟨M,pm,hm,lm⟩ := ih J ltJ (hom.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨u,hf⟩)))
    obtain ⟨N,pn,hn,ln⟩ := ih C ltC (colonHomogeneous hom hf)
    let shift (t : Ideal (BiPoly h) × (ℤ × ℤ)) := (t.1,u+t.2)
    refine ⟨M ++ N.map shift,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact ⟨ltJ.le.trans (pm t ht).1,(pm t ht).2⟩
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact ⟨ltC.le.trans (pn s hs).1,(pn s hs).2⟩
    · intro d
      rw [conePieceColonCut I hom hf d,hm d,hn (d-u),List.map_append,List.sum_append,List.map_map]
      simp [shift,Function.comp_def,sub_sub]
    · intro p
      rw [localLengthCut I f p,lm p,ln p,List.map_append,List.sum_append,List.map_map]
      rfl

open Classical in
private theorem minimalFactorCount {h : ℕ} {I : Ideal (BiPoly h)}
    (L : List (Ideal (BiPoly h) × (ℤ × ℤ)))
    (prime : ∀ t ∈ L, I ≤ t.1 ∧ t.1.IsPrime ∧ t.1.IsHomogeneous (coneDegreeSpace h))
    (p : PrimeSpectrum (BiPoly h)) (minimal : p.asIdeal ∈ I.minimalPrimes) :
    (L.map (fun t => coneLocalQuotientLength t.1 p)).sum = ((L.map Prod.fst).count p.asIdeal : ℕ) := by
  classical
  have term (t) (ht : t ∈ L) : coneLocalQuotientLength t.1 p = if t.1=p.asIdeal then 1 else 0 := by
    let S := Localization.AtPrime p.asIdeal
    by_cases eqn : t.1=p.asIdeal
    · rw [ite_eq_left eqn,eqn]
      change Module.length S (S ⧸ p.asIdeal.map (algebraMap _ S)) = 1
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S]
      exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal S).out)
    · have outside : ¬t.1 ≤ p.asIdeal := fun le => eqn (le.antisymm (minimal.2 ⟨(prime t ht).2.1,(prime t ht).1⟩ le))
      rw [ite_eq_right eqn]
      change Module.length S (S ⧸ t.1.map (algebraMap _ S)) = 0
      rw [IsLocalization.AtPrime.map_eq_top_of_not_le S outside]
      exact Module.length_eq_zero
  have same := List.map_congr_left (l := L) term
  rw [same]
  clear same term prime
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases eqn : a.1=p.asIdeal <;> simp [eqn,ih,add_comm]

open Classical in
/-- At a minimal prime the local length counts precisely the factors with that
prime. Shifts affect individual pieces but do not enter this count. -/
theorem coneMinimalPrimeFactors {h : ℕ} (I : Ideal (BiPoly h)) (hom : I.IsHomogeneous (coneDegreeSpace h)) :
    ∃ L : List (Ideal (BiPoly h) × (ℤ × ℤ)),
      (∀ t ∈ L, I ≤ t.1 ∧ t.1.IsPrime ∧ t.1.IsHomogeneous (coneDegreeSpace h)) ∧
      (∀ d, conePieceDimension I d = (L.map (fun t => conePieceDimension t.1 (d-t.2))).sum) ∧
      ∀ p : PrimeSpectrum (BiPoly h), p.asIdeal ∈ I.minimalPrimes →
        coneLocalQuotientLength I p = ((L.map Prod.fst).count p.asIdeal : ℕ) := by
  classical
  obtain ⟨L,prime,dims,lens⟩ := conePrimeFiltration I hom
  refine ⟨L,prime,dims,fun p minimal => ?_⟩
  rw [lens]
  exact minimalFactorCount L prime p minimal

end
end SquareFreeQuintic
