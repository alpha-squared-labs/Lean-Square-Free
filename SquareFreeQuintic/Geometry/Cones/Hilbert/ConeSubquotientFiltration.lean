/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConePrimeFiltration
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Localization.Colon
import Mathlib.Tactic

/-! Lengths and Hilbert pieces of ideal subquotients on the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Length of the image of the localized numerator in the quotient by the localized denominator. -/
def coneLocalSubquotientLength {R : Type*} [CommRing R] (I J : Ideal R) (p : PrimeSpectrum R) : ℕ∞ :=
  let S := Localization.AtPrime p.asIdeal
  let g := algebraMap R S
  Module.length S (Submodule.map (I.map g).mkQ (J.map g))

private theorem imageLengthStep {R : Type*} [CommRing R] (I J : Ideal R) (x : R) (hx : x∈J) :
    let V (A : Ideal R) := Submodule.map A.mkQ J
    let C := I.colon {x}
    let K := I ⊔ Ideal.span {x}
    Module.length R (V I) = Module.length R (R ⧸ C) + Module.length R (V K) := by
  intro V C K
  let μ := TauCeti.ColonQuotient.mulColon R I x
  let π := (Ideal.Quotient.factorₐ R (show I ≤ K from le_sup_left)).toLinearMap
  let m := μ.codRestrict (V I) (by
    intro z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I := C) z
    exact ⟨x*r,J.mul_mem_right _ hx,TauCeti.ColonQuotient.mulColon_mk R I x r |>.symm⟩)
  let q := (π.domRestrict (V I)).codRestrict (V K) (by
    rintro ⟨_,r,hr,rfl⟩
    exact ⟨r,hr,rfl⟩)
  apply Module.length_eq_add_of_exact m q
  · intro a b eqn
    exact TauCeti.ColonQuotient.mulColon_injective R I x (congrArg Subtype.val eqn)
  · rintro ⟨_,r,hr,rfl⟩
    exact ⟨⟨I.mkQ r,r,hr,rfl⟩,rfl⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨r,hr⟩ := (TauCeti.ColonQuotient.exact_mulColon_factorₐ R I x z.val).mp (congrArg Subtype.val hz)
      exact ⟨r,Subtype.ext hr⟩
    · rintro ⟨r,rfl⟩
      exact Subtype.ext ((TauCeti.ColonQuotient.exact_mulColon_factorₐ R I x _).mpr ⟨r,rfl⟩)

private theorem localSubquotientStep {R : Type*} [CommRing R] (I J : Ideal R) (x : R) (hx : x∈J) (p : PrimeSpectrum R) :
    coneLocalSubquotientLength I J p = coneLocalQuotientLength (I.colon {x}) p +
      coneLocalSubquotientLength (I ⊔ Ideal.span {x}) J p := by
  let S := Localization.AtPrime p.asIdeal
  let g := algebraMap R S
  have colon : (I.colon {x}).map g = (I.map g).colon {g x} := by
    rw [← Ideal.colon_span, IsLocalization.map_colon p.asIdeal.primeCompl S I _ (Submodule.fg_span_singleton x),
      Ideal.map_span,Set.image_singleton,Ideal.colon_span]
  have cut : (I ⊔ Ideal.span {x}).map g=I.map g ⊔ Ideal.span {g x} := by
    rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton]
  change Module.length S (Submodule.map (I.map g).mkQ (J.map g)) =
    Module.length S (S ⧸ (I.colon {x}).map g) + Module.length S (Submodule.map ((I ⊔ Ideal.span {x}).map g).mkQ (J.map g))
  rw [cut,colon]
  exact imageLengthStep (I.map g) (J.map g) (g x) (Ideal.mem_map_of_mem _ hx)

/-- A single list computes both the graded dimensions of J/I and its local lengths.
Every factor lies over any ideal N which annihilates J/I. Local lengths may be infinite
at arbitrary primes. No subtraction of lengths is needed. -/
theorem coneSubquotientPrimeFiltration {h : ℕ} (I J N : Ideal (BiPoly h)) (le : I≤J)
    (hi : I.IsHomogeneous (coneDegreeSpace h)) (hj : J.IsHomogeneous (coneDegreeSpace h)) (ann : N*J≤I) :
    ∃ L : List (Ideal (BiPoly h) × (ℤ × ℤ)),
      (∀ t ∈ L, N≤t.1 ∧ t.1.IsPrime ∧ t.1.IsHomogeneous (coneDegreeSpace h)) ∧
      (∀ d, conePieceDimension I d-conePieceDimension J d =
        (L.map (fun t => conePieceDimension t.1 (d-t.2))).sum) ∧
      ∀ p, coneLocalSubquotientLength I J p = (L.map (fun t => coneLocalQuotientLength t.1 p)).sum := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases eqn : I=J
    · subst I
      refine ⟨[],by simp,by simp,fun p => ?_⟩
      let S := Localization.AtPrime p.asIdeal
      let K := J.map (algebraMap _ S)
      change Module.length S (Submodule.map K.mkQ K) = 0
      rw [Submodule.mkQ_map_self]
      exact Module.length_eq_zero
    obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le eqn)
    obtain ⟨u,nu⟩ := not_forall.mp (mt (hi.mem_iff _).mpr nr)
    let x := (DirectSum.decompose (coneDegreeSpace h) r u : BiPoly h)
    have hx : x∈J := hj u hr
    have deg : x∈coneDegreeSpace h u := (DirectSum.decompose (coneDegreeSpace h) r u).property
    let K := I ⊔ Ideal.span {x}
    have lt : I<K := lt_of_le_of_ne le_sup_left (fun e => nu (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))
    have kJ : K≤J := sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    obtain ⟨M,pm,hm,lm⟩ := ih K lt kJ (hi.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,deg⟩))) (ann.trans lt.le)
    obtain ⟨F,pf,hf,lf⟩ := conePrimeFiltration (I.colon {x}) (colonHomogeneous hi deg)
    have inside : N≤I.colon {x} := fun z hz => Submodule.mem_colon_singleton.mpr (ann (Ideal.mul_mem_mul hz hx))
    let shift (t : Ideal (BiPoly h) × (ℤ × ℤ)) := (t.1,u+t.2)
    refine ⟨F.map shift ++ M,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact ⟨inside.trans (pf s hs).1,(pf s hs).2⟩
      · exact pm t ht
    · intro d
      rw [List.map_append,List.sum_append,List.map_map,←hm d,conePieceColonCut I hi deg d,hf (d-u)]
      simp only [Function.comp_def,shift,←sub_sub]
      ring
    · intro p
      rw [localSubquotientStep I J x hx p,lf p,lm p,List.map_append,List.sum_append,List.map_map]
      rfl

end
end SquareFreeQuintic
