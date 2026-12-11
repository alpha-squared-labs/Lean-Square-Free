/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.Quotient.Colon
import Mathlib.Tactic

/-! One-dimensional local multiplicities of a pencil and its general member. -/

@[expose] public section
namespace SquareFreeQuintic

open Ideal IsLocalRing
open scoped nonZeroDivisors
noncomputable section

private theorem principalColengthFinite {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R] {x : R} (hx : x ≠ 0) :
    Module.length R (R ⧸ Ideal.span {x}) ≠ ⊤ := by
  let I : Ideal R := Ideal.span {x}
  by_cases u : IsUnit x
  · rw [show Ideal.span {x} = (⊤ : Ideal R) from Ideal.span_singleton_eq_top.mpr u]
    simp [Module.length_eq_zero]
  let _ : IsArtinianRing (R ⧸ I) := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I
    (Ideal.mem_minimalPrimes_of_ne_bot (by simpa [I,Ideal.span_singleton_eq_bot] using hx)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (not_not.mp (notMem_maximalIdeal.not.mpr u)))))
  rw [Module.length_eq_of_surjective (R := R ⧸ I) (S := R) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

private theorem principalProductColength {R : Type*} [CommRing R] [IsDomain R]
    (x y : R) (hy : y ≠ 0) :
    Module.length R (R ⧸ Ideal.span {x*y}) =
      Module.length R (R ⧸ Ideal.span {x}) + Module.length R (R ⧸ Ideal.span {y}) := by
  let I : Ideal R := Ideal.span {x*y}
  have C : I.colon {y} = Ideal.span {x} := by
    ext z
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    constructor
    · intro h
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton'.mp h
      exact Ideal.mem_span_singleton'.mpr ⟨w,mul_right_cancel₀ hy
        (by simpa only [mul_assoc] using hw)⟩
    · intro h
      obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton'.mp h
      exact Ideal.mem_span_singleton'.mpr ⟨w,by ring⟩
  have U : I ⊔ Ideal.span {y} = Ideal.span {y} := sup_eq_right.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((Ideal.span {y}).mul_mem_left _ (Ideal.mem_span_singleton_self y))))
  have H := Module.length_eq_add_of_exact (TauCeti.ColonQuotient.mulColon R I y)
    (Ideal.Quotient.factorₐ R (show I ≤ I ⊔ Ideal.span {y} from le_sup_left)).toLinearMap
    (TauCeti.ColonQuotient.mulColon_injective R I y)
    (Ideal.Quotient.factor_surjective (show I ≤ I ⊔ Ideal.span {y} from le_sup_left))
    (TauCeti.ColonQuotient.exact_mulColon_factorₐ R I y)
  rwa [C,U] at H

private theorem principalPowerColength {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (hx : x ≠ 0) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span {x^n}) = (n:ℕ∞)*Module.length R (R ⧸ Ideal.span {x}) := by
  induction n with
  | zero => simp [Module.length_eq_zero]
  | succ n ih => rw [pow_succ,principalProductColength _ _ hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Divisibility in a finite birational algebra compares the two original
principal colengths. A single denominator clears every power of the quotient. -/
theorem curvePrincipalColengthLe {R K : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Ring.DimensionLEOne R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B] (f g : R) (hf : f ≠ 0) (hg : g ≠ 0)
    (divides : algebraMap R B f ∣ algebraMap R B g) :
    Module.length R (R ⧸ Ideal.span {f}) ≤ Module.length R (R ⧸ Ideal.span {g}) := by
  obtain ⟨u,hu⟩ := divides
  have fg : B.toSubmodule.FG := Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite R B))
  obtain ⟨d,hd,clear⟩ := FractionalIdeal.isFractional_of_fg (S := R⁰) fg
  have live := mem_nonZeroDivisors_iff_ne_zero.mp hd
  let l (x : R) := Module.length R (R ⧸ Ideal.span {x})
  let len (x : R) := (l x).toNat
  have finite {x : R} (hx : x ≠ 0) : (len x : ℕ∞) = l x :=
    ENat.natCast_toNat (principalColengthFinite hx)
  have bound (n : ℕ) : n*len f ≤ len d + n*len g := by
    obtain ⟨w,hw⟩ := clear ((u : K)^n) (show (u : K)^n ∈ B.toSubmodule from B.pow_mem u.property n)
    have rel : algebraMap R K g = algebraMap R K f * (u : K) := congrArg Subtype.val hu
    have eq : d * g^n = w * f^n := by
      apply IsFractionRing.injective R K
      rw [map_mul,map_pow,rel,mul_pow,map_mul,map_pow,hw,Algebra.smul_def]
      ring
    have incl : Ideal.span {d*g^n} ≤ Ideal.span {f^n} := Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨w,eq.symm⟩))
    have order := Module.length_le_of_surjective (Submodule.factor incl) (Submodule.factor_surjective incl)
    change Module.length R (R ⧸ Ideal.span {f^n}) ≤ Module.length R (R ⧸ Ideal.span {d*g^n}) at order
    rw [principalProductColength _ _ (pow_ne_zero n hg),principalPowerColength _ hf,
      principalPowerColength _ hg] at order
    change (n:ℕ∞)*l f ≤ l d + (n:ℕ∞)*l g at order
    rw [← finite hf,← finite hg,← finite live,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add] at order
    exact_mod_cast order
  have lenle : len f ≤ len g := by
    by_contra! h
    have lift := Nat.mul_le_mul_left (len d+1) (show len g+1 ≤ len f by omega)
    have cmp := bound (len d+1)
    rw [Nat.mul_add,mul_one] at lift
    omega
  rw [show Module.length R (R ⧸ Ideal.span {f}) = l f from rfl,
    show Module.length R (R ⧸ Ideal.span {g}) = l g from rfl,←finite hf,←finite hg]
  exact_mod_cast lenle

private theorem principalGenerators {R : Type*} [CommRing R] [IsDomain R]
    (a b d : R) (d0 : d ≠ 0) (gen : Ideal.span {a,b} = Ideal.span {d}) :
    ∃ x y : R, a = d*x ∧ b = d*y ∧ Ideal.span {x,y} = ⊤ := by
  have m (t : R) (ht : t ∈ ({a,b} : Set R)) : t ∈ Ideal.span {d} :=
    gen ▸ Ideal.subset_span ht
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton'.mp (m a (by simp))
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (m b (by simp))
  refine ⟨x,y,by simpa [mul_comm] using hx.symm,by simpa [mul_comm] using hy.symm,?_⟩
  have dmem : d ∈ Ideal.span ({a,b} : Set R) := gen.symm ▸ Ideal.mem_span_singleton_self d
  rw [Ideal.span_insert] at dmem
  obtain ⟨u,hu,v,hv,add⟩ := Submodule.mem_sup.mp dmem
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton'.mp hu
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton'.mp hv
  have one : s*x+t*y = 1 := mul_left_cancel₀ d0 (calc
    d*(s*x+t*y) = s*a+t*b := by rw [←hx,←hy]; ring
    _ = d := add
    _ = d*1 := (mul_one d).symm)
  exact (Ideal.eq_top_iff_one _).mpr (one ▸ (Ideal.span {x,y}).add_mem
    ((Ideal.span {x,y}).mul_mem_left s (Ideal.subset_span (by simp)))
    ((Ideal.span {x,y}).mul_mem_left t (Ideal.subset_span (by simp))))

/-- On a semilocal Dedekind ring, all but finitely many constant combinations
of two given elements generate the entire pencil ideal. -/
theorem curvePencilPrincipalOffFinite {k B : Type*} [Field k] [CommRing B] [IsDedekindDomain B]
    [Algebra k B] (finite : {p : Ideal B | p.IsMaximal}.Finite) (a b : B) (ha : a ≠ 0) :
    {t : k | Ideal.span {a-algebraMap k B t*b} ≠ Ideal.span {a,b}}.Finite := by
  classical
  let _ : IsPrincipalIdealRing B := IsPrincipalIdealRing.of_finite_maximals finite
  have principal := (Ideal.span ({a,b} : Set B)).span_singleton_generator
  let d := Submodule.IsPrincipal.generator (Ideal.span ({a,b} : Set B))
  have d0 : d ≠ 0 := fun h => ha (by
    have mem : a ∈ Ideal.span ({a,b} : Set B) := Ideal.subset_span (by simp)
    rw [← principal,show Submodule.IsPrincipal.generator (Ideal.span ({a,b} : Set B)) = d from rfl,
      h,Ideal.span_singleton_zero] at mem
    exact mem)
  obtain ⟨x,y,hx,hy,top⟩ := principalGenerators a b d d0 principal.symm
  apply (finite.biUnion (t := fun p => {t : k | x-algebraMap k B t*y ∈ p}) (fun p hp => ?_)).subset
  · rintro t bad
    have unit : ¬ IsUnit (x-algebraMap k B t*y) := by
      intro h
      apply bad
      rw [← principal]
      change Ideal.span {a-algebraMap k B t*b} = Ideal.span {d}
      rw [hx,hy,show d*x-algebraMap k B t*(d*y) = d*(x-algebraMap k B t*y) by ring]
      exact Ideal.span_singleton_mul_right_unit h _
    obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal _ (fun h => unit (Ideal.span_singleton_eq_top.mp h))
    exact Set.mem_iUnion₂.mpr ⟨p,hp,le (Ideal.mem_span_singleton_self _)⟩
  · let _ : p.IsMaximal := hp
    apply Set.Subsingleton.finite
    intro s hs t ht
    by_contra ne
    have sub := p.sub_mem hs ht
    change (x-algebraMap k B s*y)-(x-algebraMap k B t*y) ∈ p at sub
    have diff : (x-algebraMap k B s*y)-(x-algebraMap k B t*y) = algebraMap k B (t-s)*y := by
      rw [map_sub]; ring
    rw [diff] at sub
    have delta : t-s ≠ 0 := sub_ne_zero.mpr (Ne.symm (show s ≠ t from ne))
    have ymem := (p.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr delta).map (algebraMap k B))).mp sub
    have xmem : x ∈ p := by
      simpa only [sub_add_cancel] using p.add_mem hs (p.mul_mem_left (algebraMap k B s) ymem)
    exact hp.ne_top (top ▸ Ideal.span_le.mpr (by rintro _ (rfl|rfl); exacts [xmem,ymem]) |> top_unique)

/-- The minimum principal colength of a pencil at a curve is attained
off a finite exceptional set. The comparison applies to all members
of the base ideal, including combinations with local coefficients. -/
theorem curvePencilColengthOffFinite {k R K : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.DimensionLEOne R] [Algebra k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Module.Finite R (integralClosure R K)]
    (a b : R) (ha : a ≠ 0) (vanishes : a ∈ maximalIdeal R) :
    ∃ bad : Set k, bad.Finite ∧ ∀ t ∉ bad, let f := a-algebraMap k R t*b
      f ≠ 0 ∧ ∀ g ∈ Ideal.span ({a,b} : Set R), g ≠ 0 →
        Module.length R (R ⧸ Ideal.span {f}) ≤ Module.length R (R ⧸ Ideal.span {g}) := by
  let B := integralClosure R K
  let _ : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  let _ : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let _ : IsDedekindRing B := {}
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  let _ : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  let A := algebraMap R B
  have inj : Function.Injective A := fun x y eq => IsFractionRing.injective R K (congrArg Subtype.val eq)
  have live : A a ≠ 0 := (map_ne_zero_iff A inj).2 ha
  have finite : {p : Ideal B | p.IsMaximal}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {A a})).subset (fun p hp => by
      let _ : p.IsMaximal := hp
      have max := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) p
      have eq : p.under R = maximalIdeal R := max.eq_of_le (maximalIdeal.isMaximal R).ne_top
        (le_maximalIdeal max.ne_top)
      have mem : A a ∈ p := by
        change a ∈ p.under R
        rw [eq]
        exact vanishes
      exact Ideal.mem_minimalPrimes_of_ne_bot (by simpa [Ideal.span_singleton_eq_bot] using live)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem)))
  let bad := {t : k | Ideal.span {A a-algebraMap k B t*A b} ≠ Ideal.span {A a,A b}}
  refine ⟨bad,curvePencilPrincipalOffFinite finite _ _ live,?_⟩
  intro t ht
  let f := a-algebraMap k R t*b
  change f ≠ 0 ∧ ∀ g ∈ Ideal.span ({a,b} : Set R), g ≠ 0 →
    Module.length R (R ⧸ Ideal.span {f}) ≤ Module.length R (R ⧸ Ideal.span {g})
  have value : A f = A a-algebraMap k B t*A b := by
    simp only [f,map_sub,map_mul,A,IsScalarTower.algebraMap_apply k R B]
  have gen : Ideal.span {A f} = Ideal.span {A a,A b} := by
    rw [value]
    exact not_not.mp ht
  have hf : f ≠ 0 := fun hz => live (by
    have mem : A a ∈ Ideal.span ({A a,A b} : Set B) := Ideal.subset_span (by simp)
    rw [←gen,hz,map_zero,Ideal.span_singleton_zero] at mem
    exact mem)
  refine ⟨hf,fun g hg hgn => curvePrincipalColengthLe (integralClosure R K) f g hf hgn ?_⟩
  apply Ideal.mem_span_singleton.mp
  have m := Ideal.mem_map_of_mem A hg
  rw [Ideal.map_span,Set.image_pair,←gen] at m
  exact m

end
end SquareFreeQuintic
