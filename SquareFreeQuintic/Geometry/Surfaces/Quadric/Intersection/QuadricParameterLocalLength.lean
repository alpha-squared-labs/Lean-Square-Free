/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Length
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneLineOrders
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic

open Polynomial IsLocalRing
noncomputable section

/-- The prime of a finite point of a polynomial parameter line. -/
def quadricParameterIdeal {k : Type*} [Field k] (t : k) : Ideal (Polynomial k) :=
  RingHom.ker (Polynomial.evalRingHom t)

instance quadricParameterIdealPrime {k : Type*} [Field k] (t : k) : (quadricParameterIdeal t).IsPrime :=
  RingHom.ker_isPrime _

private theorem quadricParameterIdeal_eq {k : Type*} [Field k] (t : k) :
    quadricParameterIdeal t=Ideal.span {X-C t} := by
  ext F
  rw [Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot]
  rfl

private def parameterResidue {k : Type*} [Field k] (t : k) : Localization.AtPrime (quadricParameterIdeal t) →+* k :=
  IsLocalization.lift (M := (quadricParameterIdeal t).primeCompl) (g := Polynomial.evalRingHom t)
    (fun b => IsUnit.mk0 _ b.property)

private theorem parameterResidueValue {k : Type*} [Field k] (t : k) (F : Polynomial k) :
    parameterResidue t (algebraMap _ (Localization.AtPrime (quadricParameterIdeal t)) F)=F.eval t :=
  IsLocalization.lift_eq _ _

private theorem parameterUnit {k : Type*} [Field k] (t : k) (z : Localization.AtPrime (quadricParameterIdeal t)) :
    IsUnit z ↔ parameterResidue t z≠0 := by
  constructor
  · intro h
    exact (h.map _).ne_zero
  · obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq (quadricParameterIdeal t).primeCompl z
    intro hz
    apply (IsLocalization.AtPrime.isUnit_mk'_iff _ _ a b).mpr
    change a.eval t≠0
    intro zero
    apply hz
    change IsLocalization.lift _ (IsLocalization.mk' _ a b)=0
    rw [IsLocalization.lift_mk',show (Polynomial.evalRingHom t) a=0 from zero,zero_mul]

set_option maxHeartbeats 1000000 in
/-- A rational parameter recovered by a quotient of chart functions with
unit denominator identifies the ambient local intersection with the
parameter root multiplicity. The kernel specifies the scheme cut out by
the coordinate equation. -/
theorem quadricParameterLocalIntersection {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (t : k) (m : Ideal R) [m.IsPrime]
    (f : R →ₐ[k] Localization.AtPrime (quadricParameterIdeal t))
    (atPoint : ∀ a : R, IsUnit (f a) ↔ a∉m)
    (a L num den : R) (ker : RingHom.ker f.toRingHom=Ideal.span {a}) (denLive : den∉m)
    (parameter : f num=f den*algebraMap (Polynomial k) _ X)
    (F : Polynomial k) (live : F≠0)
    (restriction : Associated (f L) (algebraMap (Polynomial k) _ F)) :
    let S := Localization.AtPrime m
    planeLocalIntersection (algebraMap R S a) (algebraMap R S L) = (F.rootMultiplicity t:ℕ∞) := by
  intro S
  let T := Localization.AtPrime (quadricParameterIdeal t)
  let φ : R →+* S := algebraMap R S
  let ψ : Polynomial k →+* T := algebraMap (Polynomial k) T
  have units (v : m.primeCompl) : IsUnit (f v) := (atPoint _).mpr v.property
  let g : S →+* T := IsLocalization.lift (M := m.primeCompl) units
  have gval (r : R) : g (φ r)=f r := IsLocalization.lift_eq units r
  have refl (s : S) (u : IsUnit (g s)) : IsUnit s := by
    obtain ⟨r,b,rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl s
    apply (IsLocalization.AtPrime.isUnit_mk'_iff S m r b).mpr
    apply (atPoint r).mp
    change IsUnit (IsLocalization.lift units (IsLocalization.mk' S r b)) at u
    rw [IsLocalization.lift_mk'] at u
    exact ((Commute.all _ _).isUnit_mul_iff.mp u).1
  have gen : ψ X∈g.range := ⟨IsLocalization.mk' S num ⟨den,denLive⟩,
    (IsLocalization.lift_mk'_spec units num (ψ X) ⟨den,denLive⟩).mpr parameter⟩
  have poly (P : Polynomial k) : ψ P∈g.range := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact g.range.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      have atC : ψ (Polynomial.C c)∈g.range := ⟨φ (algebraMap k R c),by
        rw [gval,f.commutes]
        exact (IsScalarTower.algebraMap_apply k (Polynomial k) T c)⟩
      exact g.range.mul_mem atC (g.range.pow_mem gen n)
  have onto : Function.Surjective g := by
    intro z
    obtain ⟨p,q,rfl⟩ := IsLocalization.exists_mk'_eq (quadricParameterIdeal t).primeCompl z
    obtain ⟨u,hu⟩ := poly p
    obtain ⟨v,hv⟩ := poly (q:Polynomial k)
    let w := (refl v (hv.symm ▸ IsLocalization.map_units T q)).unit
    have val : (w:S)=v := IsUnit.unit_spec _
    refine ⟨u*(↑w⁻¹:S),IsLocalization.eq_mk'_iff_mul_eq.mpr ?_⟩
    change g (u*(↑w⁻¹:S))*ψ q = ψ p
    rw [←hv,← map_mul,←val,mul_assoc,Units.inv_mul,mul_one,hu]
  have gker : RingHom.ker g=Ideal.span {φ a} := by
    have kg : RingHom.ker g=(RingHom.ker f.toRingHom).map φ := by
      ext s
      obtain ⟨p,q,rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl s
      rw [IsLocalization.mk'_mem_map_algebraMap_iff m.primeCompl]
      change g (IsLocalization.mk' S p q)=0 ↔ ∃ u∈m.primeCompl, f (u*p)=0
      rw [show g (IsLocalization.mk' S p q)=0 ↔ f p=0 by
        change IsLocalization.lift units (IsLocalization.mk' S p q)=0 ↔ f p=0
        rw [IsLocalization.lift_mk'_spec,mul_zero]; rfl]
      constructor
      · intro zero; exact ⟨1,m.primeCompl.one_mem,by rwa [one_mul]⟩
      · rintro ⟨r,hr,zero⟩
        rw [map_mul] at zero
        exact (mul_eq_zero.mp zero).resolve_left ((atPoint r).mpr hr).ne_zero
    rw [kg,ker,Ideal.map_span,Set.image_singleton]
  obtain ⟨u,hu⟩ := restriction
  obtain ⟨v,hv⟩ := onto (u:T)
  have uv := refl v (hv.symm ▸ u.isUnit)
  have onLine : g (φ L*v)=ψ F := by rw [map_mul,gval,hv]; exact hu
  have eq := planeLineIntersectionOrder t (quadricParameterIdeal t) (quadricParameterIdeal_eq t) g onto
    (φ a) (φ L*v) gker F live onLine
  have same : Ideal.span ({φ a,φ L*v}:Set S)=Ideal.span {φ a,φ L} := by
    rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_singleton_mul_right_unit uv]
  change Module.length S (S ⧸ Ideal.span ({φ a,φ L*v}:Set S)) = _ at eq
  change Module.length S (S ⧸ Ideal.span ({φ a,φ L}:Set S)) = _
  rwa [same] at eq

end
end SquareFreeQuintic
