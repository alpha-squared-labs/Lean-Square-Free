/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertColon
public import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreRegularCutColon
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.Tactic

/-! Ordinary homogeneous prime factors for the degree and the generic lengths. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Filter
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type*} [Field k] {r : ℕ}
private abbrev A (r : ℕ) (k : Type*) [Field k] := MvPolynomial (Fin r) k
private abbrev homogeneous (I : Ideal (A r k)) := ∀ p∈I, ∀ j, homogeneousComponent j p∈I

/-- Dimension is antitone for the degree filtration on arbitrary coordinate quotients. -/
theorem fibreCentreQuotientDimension {I J : Ideal (MvPolynomial (Fin r) k)} (le : I≤J) :
    affineDimension J≤affineDimension I := by
  apply natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [coordinateHilbert_eventually J] with n h
    rw [←h]; positivity
  · filter_upwards [coordinateHilbert_eventually I,coordinateHilbert_eventually J] with n hi hj
    rw [←hj,←hi]
    exact_mod_cast quotient_hilbert_le I J le n

private theorem graded (I : Ideal (A r k)) : homogeneous I ↔ I.IsHomogeneous (homogeneousSubmodule (Fin r) k) := by
  constructor
  · intro hi j a ha
    exact (decomposition.decompose'_apply a j).symm ▸ hi a ha j
  · intro hi a ha j
    exact (mem_iff_homogeneousComponent_mem hi a).mp ha j

private theorem witness {I : Ideal (A r k)} (hom : homogeneous I) (proper : I≠⊤) (np : ¬I.IsPrime) :
    ∃ d, ∃ f g : A r k, f.IsHomogeneous d ∧ f∉I ∧ g∉I ∧ g*f∈I := by
  by_contra! bad
  apply np (((graded I).mp hom).isPrime_of_homogeneous_mem_or_mem proper ?_)
  rintro x y ⟨d,hd⟩ _ prod
  by_cases hx : x∈I
  · exact Or.inl hx
  · exact Or.inr (by_contra fun hy => bad d x y hd hx hy (mul_comm x y ▸ prod))

private theorem nonprimeSplit (I : Ideal (A r k)) (hom : homogeneous I) (top : I≠⊤) (prime : ¬I.IsPrime) :
    ∃ d,∃ f : A r k, f.IsHomogeneous d ∧ I<I⊔Ideal.span {f} ∧ I<I.colon {f} ∧
      homogeneous (I⊔Ideal.span {f}) ∧ homogeneous (I.colon {f}) := by
  obtain ⟨d,f,g,hf,nf,ng,prod⟩ := witness hom top prime
  let J := I⊔Ideal.span {f}
  let C := I.colon {f}
  have ltJ : I<J := lt_of_le_of_ne le_sup_left (fun e => nf (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
  have ltC : I<C := lt_of_le_of_ne Ideal.le_colon (fun e => ng (e ▸ Submodule.mem_colon_singleton.mpr prod))
  have hj : homogeneous J := (graded J).mpr (((graded I).mp hom).sup
    (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨d,hf⟩)))
  have hc : homogeneous C := by
    intro a ha j
    have eqn := hom (a*f) (Submodule.mem_colon_singleton.mp ha) (j+d)
    rw [hf.homogeneousComponent_mul_right,ite_eq_left (Nat.le_add_left d j),Nat.add_sub_cancel] at eqn
    exact Submodule.mem_colon_singleton.mpr eqn
  exact ⟨d,f,hf,ltJ,ltC,hj,hc⟩

private theorem topPolynomial : coordinateHilbert (⊤ : Ideal (A r k))=0 := by
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually (⊤ : Ideal (A r k))] with n eqn
  rw [←eqn]
  simp [Module.finrank_zero_of_subsingleton]

/-- Prime factors with a finite list of homogeneous intermediate quotients.
Any sequence regular on these quotients preserves the local length sum. -/
theorem fibreCentreSectionPrimeFactors (I : Ideal (MvPolynomial (Fin r) k))
    (hom : ∀ p∈I, ∀ j, homogeneousComponent j p∈I) :
    ∃ (L : List (PrimeSpectrum (MvPolynomial (Fin r) k))) (W : List (Ideal (MvPolynomial (Fin r) k))),
      (∀ p∈L, I≤p.asIdeal ∧ ∀ f∈p.asIdeal, ∀ n, homogeneousComponent n f∈p.asIdeal) ∧
      (∀ h, affineDimension I≤h → (coordinateHilbert I).coeff h =
        (L.map (fun p => (coordinateHilbert p.asIdeal).coeff h)).sum) ∧
      (∀ J∈W,∀ g∈J,∀ n,homogeneousComponent n g∈J) ∧
      ∀ cuts : List (MvPolynomial (Fin r) k),(∀ J∈W,fibreCentreCutsRegular J cuts) → ∀ q,
        coneLocalQuotientLength (fibreCentreCutIdeal I cuts) q=
          (L.map (fun p => coneLocalQuotientLength (fibreCentreCutIdeal p.asIdeal cuts) q)).sum := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases top : I=⊤
    · subst I
      refine ⟨[],[],by simp,by simp [topPolynomial],by simp,fun cuts _ q => ?_⟩
      have top : fibreCentreCutIdeal (⊤ : Ideal (A r k)) cuts=⊤ := by
        simpa only [bot_sup_eq,sup_top_eq] using fibreCentreCutIdealSup (⊥ : Ideal (A r k)) ⊤ cuts
      simp [top,coneLocalQuotientLength,Ideal.map_top,Module.length_eq_zero]
    by_cases prime : Ideal.IsPrime I
    · exact ⟨[⟨I,prime⟩],[],by simpa using (And.intro (le_refl I) hom),by simp,by simp,by simp⟩
    obtain ⟨d,f,hf,ltJ,ltC,hj,hc⟩ := nonprimeSplit I hom top prime
    let J := I⊔Ideal.span {f}
    let C := I.colon {f}
    obtain ⟨M,V,pm,hm,vm,lm⟩ := ih J ltJ hj
    obtain ⟨N,W,pn,hn,wn,ln⟩ := ih C ltC hc
    refine ⟨M++N,J::(V++W),?_,?_,?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact ⟨ltJ.le.trans (pm p h).1,(pm p h).2⟩
      · exact ⟨ltC.le.trans (pn p h).1,(pn p h).2⟩
    · intro h bound
      have bj := (fibreCentreQuotientDimension ltJ.le).trans bound
      have bc := (fibreCentreQuotientDimension ltC.le).trans bound
      have eqn := congrArg (fun P : Polynomial ℚ => P.coeff h) (fibreCentreHilbertColonPolynomial I hom hf)
      rw [Polynomial.coeff_add,coeff_taylor_high _ _ h bound,coeff_taylor_high _ _ h bj] at eqn
      rw [List.map_append,List.sum_append,←hm h bj,←hn h bc]
      exact eqn
    · intro U hu
      rcases List.mem_cons.mp hu with rfl|tail
      · exact hj
      · exact (List.mem_append.mp tail).elim (vm U) (wn U)
    · intro cuts reg q
      have rj : fibreCentreCutsRegular J cuts := reg J (by simp)
      have rv : ∀ U∈V,fibreCentreCutsRegular U cuts := fun U hu => reg U (by simp [hu])
      have rw' : ∀ U∈W,fibreCentreCutsRegular U cuts := fun U hu => reg U (by simp [hu])
      rw [List.map_append,List.sum_append,←lm cuts rv q,←ln cuts rw' q]
      exact fibreCentreCutLocalLength I f cuts rj q
/-- A finite list of homogeneous prime quotients gives both the top Hilbert
coefficient (at any degree bounding the dimension) and all localized lengths. -/
theorem fibreCentreHomogeneousPrimeFactors (I : Ideal (MvPolynomial (Fin r) k))
    (hom : ∀ p∈I, ∀ j, homogeneousComponent j p∈I) :
    ∃ L : List (PrimeSpectrum (MvPolynomial (Fin r) k)),
      (∀ p∈L, I≤p.asIdeal ∧ ∀ f∈p.asIdeal, ∀ n, homogeneousComponent n f∈p.asIdeal) ∧
      (∀ h, affineDimension I≤h → (coordinateHilbert I).coeff h =
        (L.map (fun p => (coordinateHilbert p.asIdeal).coeff h)).sum) ∧
      ∀ q, coneLocalQuotientLength I q=(L.map (fun p => coneLocalQuotientLength p.asIdeal q)).sum := by
  obtain ⟨L,W,pr,degree,_,localSum⟩ := fibreCentreSectionPrimeFactors I hom
  exact ⟨L,pr,degree,localSum [] (fun _ _ => trivial)⟩

end
end SquareFreeQuintic
