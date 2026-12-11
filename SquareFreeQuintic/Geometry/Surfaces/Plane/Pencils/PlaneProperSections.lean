/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBaseIdeals
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneNetDegrees
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

@[expose] public section
namespace SquareFreeQuintic
open Finset UniqueFactorizationMonoid
noncomputable section

/-- Choose the first homogeneous member nonzero, then avoid
each of its finitely many prime factors with the second.
Simultaneously impose all the local two-generator tests. -/
theorem planeProperPencilRows {k R P : Type*} [Field k] [Infinite k] [Finite P]
    [CommRing R] [IsDomain R] [Algebra k R] [UniqueFactorizationMonoid R] [NormalizationMonoid R]
    (G : Fin 5 → R) (live : ∃ t, G t≠0) (primitive : ∀ c, (∀ t, c ∣ G t) → IsUnit c)
    (A B : P → Fin 5 → k) (i j : P → Fin 5)
    (ai : ∀ p, A p (i p)≠0) (bi : ∀ p, B p (i p)=0) (bj : ∀ p, B p (j p)≠0) :
    ∃ u v : Fin 5 → k, (∑ t, u t • G t)≠0 ∧ IsRelPrime (∑ t, u t • G t) (∑ t, v t • G t) ∧
      ∀ p, (∑ t, u t*A p t)*(∑ t, v t*B p t)-(∑ t, v t*A p t)*(∑ t, u t*B p t)≠0 := by
  classical
  let a p := Fintype.linearCombination k (A p)
  let b p := Fintype.linearCombination k (B p)
  let net := Fintype.linearCombination k G
  obtain ⟨t,ht⟩ := live
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero k ht
  let first : Option P → Module.Dual k (Fin 5 → k) := Option.elim' (φ.comp net) a
  have nonzero (p : Option P) : ∃ w, first p w≠0 := by
    cases p with
    | none => exact ⟨Pi.single t 1,by simpa [first,net] using hφ⟩
    | some p => exact ⟨Pi.single (i p) 1,by simpa [first,a] using ai p⟩
  obtain ⟨u,hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists first nonzero
  have gu : net u ≠ 0 := fun z => hu none (by simp [first,z])
  let d p := (a p u) • b p - (b p u) • a p
  have minor (p : P) : ∃ w, d p w ≠ 0 := by
    have au : a p u≠0 := hu (some p)
    by_cases bu : b p u=0
    · exact ⟨Pi.single (j p) 1,by simpa [d,b,bu] using mul_ne_zero au (bj p)⟩
    · exact ⟨Pi.single (i p) 1,by simpa [d,a,b,bi] using mul_ne_zero bu (ai p)⟩
  let factors := (normalizedFactors (net u)).toFinset
  have avoid (q : factors) : ∃ φ : Module.Dual k (Fin 5 → k),
      (∃ w, φ w≠0) ∧ ∀ w, φ w≠0 → ¬q.val ∣ net w := by
    have hq : Prime q.val := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp q.property)
    obtain ⟨t,ht⟩ : ∃ t, ¬q.val ∣ G t := by by_contra! all; exact hq.not_isUnit (primitive _ all)
    let I : Ideal R := Ideal.span {q.val}
    let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp net
    have nz : f (Pi.single t 1)≠0 := by
      simpa [f,net,I,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] using ht
    obtain ⟨ψ,test⟩ := Module.Projective.exists_dual_ne_zero k nz
    refine ⟨ψ.comp f,⟨_,test⟩,fun w good div => ?_⟩
    have z : f w=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr div)
    exact good (by simp [z])
  choose test usable excludes using avoid
  let all : P ⊕ factors → Module.Dual k (Fin 5 → k) := Sum.elim d test
  have any (p : P ⊕ factors) : ∃ w, all p w ≠ 0 := by
    cases p with
    | inl p => exact minor p
    | inr q => exact usable q
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists all any
  have proper : IsRelPrime (net u) (net v) := by
    apply (isRelPrime_iff_no_prime_factors gu).mpr
    intro p pu pv hp
    obtain ⟨q,hq,assoc⟩ := exists_mem_normalizedFactors_of_dvd gu hp.irreducible pu
    let index : factors := ⟨q,Multiset.mem_toFinset.mpr hq⟩
    exact excludes index v (hv (.inr index)) (assoc.symm.dvd.trans pv)
  refine ⟨u,v,gu,proper,fun p => ?_⟩
  simpa [all,d,a,b,Fintype.linearCombination_apply,mul_comm] using hv (.inl p)

/-- Two constant hyperplanes generate the residual ideal simultaneously
on all charts of a finite plane base locus. The selected local generator
indices may vary from point to point and also cover unit ideals. -/
theorem planeCommonBaseSections {k P T : Type*} [Field k] [Infinite k] [Finite P]
    [CommRing T] [IsDomain T] [Algebra k T] [UniqueFactorizationMonoid T] [NormalizationMonoid T]
    (G : Fin 5 → T) (live : ∃ t, G t≠0) (primitive : ∀ c, (∀ t, c ∣ G t) → IsUnit c)
    (R : P → Type*) [∀ p, CommRing (R p)] [∀ p, Algebra k (R p)] (ρ : ∀ p, R p →ₐ[k] k)
    (unit : ∀ p x, ρ p x≠0 → IsUnit x)
    (S : ∀ p, Fin 5 → R p) (i j : P → Fin 5) (ne : ∀ p, i p≠j p)
    (generates : ∀ p, Ideal.span (Set.range (S p))=Ideal.span {S p (i p),S p (j p)}) :
    ∃ u v : Fin 5 → k, (∑ t, u t • G t)≠0 ∧ IsRelPrime (∑ t, u t • G t) (∑ t, v t • G t) ∧
      ∀ p, Ideal.span {∑ t, u t • S p t,∑ t, v t • S p t} =
      Ideal.span (Set.range (S p)) := by
  classical
  have representation (p : P) (t : Fin 5) : ∃ a b : R p,
      a*S p (i p)+b*S p (j p)=S p t ∧ (t=i p → a=1 ∧ b=0) ∧ (t=j p → a=0 ∧ b=1) := by
    by_cases hi : t=i p
    · subst t; exact ⟨1,0,by ring,by simp,fun h => (ne p h).elim⟩
    by_cases hj : t=j p
    · subst t; exact ⟨0,1,by ring,fun h => (hi h).elim,by simp⟩
    have mem : S p t ∈ Ideal.span (Set.range (S p)) := Ideal.subset_span ⟨t,rfl⟩
    rw [generates p,Ideal.mem_span_pair] at mem
    obtain ⟨a,b,eq⟩ := mem
    exact ⟨a,b,eq,fun h => (hi h).elim,fun h => (hj h).elim⟩
  choose A B rep atI atJ using representation
  obtain ⟨u,v,nonzero,proper,det⟩ := planeProperPencilRows G live primitive (fun p t => ρ p (A p t)) (fun p t => ρ p (B p t)) i j
    (fun p => by simp [(atI p (i p) rfl).1]) (fun p => by simp [(atI p (i p) rfl).2])
    (fun p => by simp [(atJ p (j p) rfl).2])
  refine ⟨u,v,nonzero,proper,fun p => ?_⟩
  let a (w : Fin 5 → k) := ∑ t, algebraMap k (R p) (w t)*A p t
  let b (w : Fin 5 → k) := ∑ t, algebraMap k (R p) (w t)*B p t
  have form (w : Fin 5 → k) : ∑ t, w t • S p t = a w*S p (i p)+b w*S p (j p) := by
    dsimp [a,b]; simp only [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [Algebra.smul_def,← rep p t]; ring
  rw [form,form,generates p]
  exact pencilIdealOfUnitMinor _ _ _ _ _ _ (unit p _ (by simpa [a,b] using det p))

/-- For the five actual residual coordinates of a primitive pencil,
one pair of global sections has no common component and generates the
full base ideal at every point of the chosen finite union of charts. -/
theorem planeResidualCommonSections {k T P : Type*} [Field k] [Infinite k] [Finite P]
    [CommRing T] [IsDomain T] [Algebra k T] [UniqueFactorizationMonoid T] [NormalizationMonoid T]
    (a Q : Fin 5 → T) (θ : Fin 5 → k) (distinct : Function.Injective θ)
    (N L : T) (v : ℕ) (primitive : IsRelPrime N L) (line : ∀ t, Prime (a t))
    (separate : Pairwise fun s t => ¬a s ∣ a t) (exactOrder : v<2 → ∀ t, ¬a t ∣ Q t)
    (root : ∀ t, a t^(min v 2)*Q t=N-algebraMap k T (θ t)*L) (live : Q 0≠0)
    (R : P → Type*) [∀ p, CommRing (R p)] [∀ p, Algebra k (R p)] (φ : ∀ p, T →ₐ[k] R p)
    (ρ : ∀ p, R p →ₐ[k] k) (unit : ∀ p x, ρ p x≠0 → IsUnit x)
    (i j : P → Fin 5) (ne : ∀ p, i p≠j p)
    (chart : ∀ p t, t≠i p → t≠j p → IsUnit (φ p (a t))) :
    let G := fun s => Q s*∏ t ∈ univ.erase s, a t^(2-min v 2)
    ∃ u w : Fin 5 → k, (∑ t, u t • G t)≠0 ∧ IsRelPrime (∑ t, u t • G t) (∑ t, w t • G t) ∧
      ∀ p, Ideal.span {φ p (∑ t, u t • G t),φ p (∑ t, w t • G t)}=Ideal.span (Set.range (φ p ∘ G)) := by
  intro G
  have diff (s t : Fin 5) (st : s≠t) : IsUnit (algebraMap k T (θ s)-algebraMap k T (θ t)) := by
    rw [← map_sub]; exact (sub_ne_zero.mpr (distinct.ne st)).isUnit.map _
  have prim := planeResidualCoordinatesPrimitive a (fun t => algebraMap k T (θ t)) Q N L (min v 2) (2-min v 2)
    0 1 (diff _ _ (by decide)) primitive line separate (fun small => exactOrder (by omega)) root
  have nonzero : ∃ t, G t≠0 := ⟨0,mul_ne_zero live (prod_ne_zero_iff.mpr (fun t _ => pow_ne_zero _ (line t).ne_zero))⟩
  have bases (p : P) := planeCoordinateBaseIdeals (φ p N) (φ p L) (φ p ∘ a) (fun t => φ p (algebraMap k T (θ t)))
    (φ p ∘ Q) (min v 2) (2-min v 2) (i p) (j p) (ne p)
    (by simpa only [map_sub] using (diff _ _ (ne p)).map (φ p)) (chart p)
    (fun t => by simpa only [Function.comp_apply,map_pow,map_mul,map_sub] using congrArg (φ p) (root t))
  obtain ⟨u,w,live,proper,localEq⟩ := planeCommonBaseSections G nonzero prim R ρ unit (fun p => φ p ∘ G)
    i j ne (fun p => by simpa only [Function.comp_def,G,map_mul,map_prod,map_pow] using (bases p).2.2)
  exact ⟨u,w,live,proper,fun p => by simpa only [map_sum,map_smul,Function.comp_apply] using localEq p⟩


end
end SquareFreeQuintic
