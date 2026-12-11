/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- After removing the indicated coordinate powers from the
net there is no common nonunit divisor. The same proof
applies to any triple and to all five coordinates. -/
theorem planeResidualCoordinatesPrimitive {R ι : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Fintype ι] [DecidableEq ι]
    (a θ Q : ι → R) (N L : R) (v m : ℕ) (i j : ι) (different : IsUnit (θ i-θ j))
    (primitive : IsRelPrime N L) (line : ∀ k, Prime (a k))
    (separate : Pairwise fun k t => ¬a k ∣ a t) (exactOrder : m≠0 → ∀ k, ¬a k ∣ Q k)
    (root : ∀ k, a k^v*Q k=N-θ k*L) :
    ∀ c, (∀ k, c ∣ Q k * ∏ t ∈ univ.erase k, a t^m) → IsUnit c := by
  intro c common
  have exclude (p : R) (hp : Prime p) (rows : ∀ k, p ∣ Q k * ∏ t ∈ univ.erase k, a t^m) : False := by
    have coprime (all : ∀ k, p ∣ Q k) : False := by
      have atRoot (k) : p ∣ N-θ k*L := root k ▸ dvd_mul_of_dvd_right (all k) _
      have diff : p ∣ (θ i-θ j)*L := by
        convert dvd_sub (atRoot j) (atRoot i) using 1; ring
      have dl := different.dvd_mul_left.mp diff
      have dn : p ∣ N := by convert dvd_add (atRoot i) (dvd_mul_of_dvd_right dl (θ i)) using 1; ring
      exact hp.not_isUnit (primitive dn dl)
    by_cases hm : m=0
    · exact coprime (fun k => by simpa [hm] using rows k)
    by_cases has : ∃ k, p ∣ a k
    · obtain ⟨k,hk⟩ := has
      have back := (hp.associated_of_dvd (line k) hk).symm.dvd
      have avoid : ¬p ∣ ∏ t ∈ univ.erase k, a t^m := hp.not_dvd_finsetProd (fun t ht h =>
        separate (mem_erase.mp ht).1.symm (back.trans (hp.dvd_of_dvd_pow h)))
      exact exactOrder hm k (back.trans ((hp.dvd_mul.mp (rows k)).resolve_right avoid))
    · apply coprime
      intro k
      exact (hp.dvd_mul.mp (rows k)).resolve_right
        (hp.not_dvd_finsetProd (fun t _ h => has ⟨t,hp.dvd_of_dvd_pow h⟩))
  by_contra nonunit
  by_cases zero : c=0
  · exact exclude (a i) (line i) (fun k => (dvd_zero _).trans (zero ▸ common k))
  obtain ⟨p,irr,div⟩ := WfDvdMonoid.exists_irreducible_factor nonunit zero
  exact exclude p irr.prime (fun k => div.trans (common k))

/-- The greatest common divisor of the original cleared coordinates
is, up to a unit, the product of the capped coordinate powers. -/
theorem planeCofactorFixedDivisor {R ι : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizedGCDMonoid R] [Fintype ι] [DecidableEq ι]
    (a θ Q : ι → R) (N L : R) (v : ℕ) (cap : v ≤ 2) (i j : ι) (different : IsUnit (θ i-θ j))
    (primitive : IsRelPrime N L) (line : ∀ k, Prime (a k))
    (separate : Pairwise fun k t => ¬a k ∣ a t) (exactOrder : v<2 → ∀ k, ¬a k ∣ Q k)
    (root : ∀ k, a k^v*Q k=N-θ k*L) :
    Associated (univ.gcd fun k => (N-θ k*L)*∏ t ∈ univ.erase k, a t^2) (∏ t, a t^v) := by
  let B := fun k => Q k*∏ t ∈ univ.erase k, a t^(2-v)
  let C := ∏ t, a t^v
  have prim := planeResidualCoordinatesPrimitive a θ Q N L v (2-v) i j different primitive line separate
    (fun nz => exactOrder (by omega)) root
  have unit : IsUnit (univ.gcd B) := prim _ (fun k => gcd_dvd (mem_univ k))
  have coords (k : ι) : (N-θ k*L)*∏ t ∈ univ.erase k, a t^2 = C*B k := by
    dsimp [C,B]
    rw [← root,← prod_erase_mul _ _ (mem_univ k)]
    have fact : (∏ t ∈ univ.erase k, a t^v)*(∏ t ∈ univ.erase k, a t^(2-v)) =
        ∏ t ∈ univ.erase k, a t^2 := by rw [← prod_mul_distrib]; simp [pow_mul_pow_sub _ cap]
    linear_combination -(a k^v*Q k)*fact
  simp_rw [coords]
  exact (univ.gcd_mul_left' B C).trans (associated_mul_unit_left _ _ unit)

/-- Actual polynomial degrees of the residual coordinates, before
using the degree of either image. A nonzero root member of a homogeneous
pencil has its full degree g even if individual leading terms cancel. -/
theorem planeResidualCoordinateDegree {k ι σ : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (a Q : ι → MvPolynomial σ k) (θ : ι → k) (N L : MvPolynomial σ k) (g v m : ℕ)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g)
    (line : ∀ i, (a i).IsHomogeneous 1) (live : ∀ i, a i≠0)
    (member : ∀ i, N-MvPolynomial.C (θ i)*L≠0)
    (root : ∀ i, a i^v*Q i=N-MvPolynomial.C (θ i)*L) (i : ι) :
    (Q i * ∏ t ∈ univ.erase i, a t^m).totalDegree + v = g+(Fintype.card ι-1)*m := by
  have qnz : Q i≠0 := fun h => member i (by rw [← root,h,mul_zero])
  have hom := (nDeg.sub (lDeg.C_mul (θ i))).totalDegree (member i)
  rw [← root i,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ (live i)) qnz,
    ((line i).pow v).totalDegree (pow_ne_zero _ (live i))] at hom
  let H := univ.erase i
  have homProd := MvPolynomial.IsHomogeneous.prod H (fun t => a t^m) (fun _ => m)
    (fun t _ => by simpa using (line t).pow m)
  have nonzero : (∏ t ∈ H, a t^m)≠0 := prod_ne_zero_iff.mpr (fun t _ => pow_ne_zero _ (live t))
  have grade := homProd.totalDegree nonzero
  simp only [H,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ] at grade
  rw [MvPolynomial.totalDegree_mul_of_isDomain qnz nonzero,grade]
  simp only [Nat.cast_id,one_mul] at hom ⊢
  omega

/-- The primitive three-coordinate system has
degree λ+2. The full degree h is measured
on the five residual forms themselves. -/
theorem planePencilNetIdentity {k σ : Type*} [Field k] (a Q : Fin 5 → MvPolynomial σ k)
    (θ : Fin 5 → k) (N L : MvPolynomial σ k) (g l v : ℕ) (I : Fin 3 ↪ Fin 5)
    (nDeg : N.IsHomogeneous g) (lDeg : L.IsHomogeneous g)
    (line : ∀ i, (a i).IsHomogeneous 1) (live : ∀ i, a i≠0) (member : ∀ i, N-MvPolynomial.C (θ i)*L≠0)
    (root : ∀ i, a i^(min v 2)*Q i=N-MvPolynomial.C (θ i)*L)
    (projected : (Q (I 0)*∏ t ∈ univ.erase (0 : Fin 3), a (I t)^(2-min v 2)).totalDegree=l+2) :
    let h := (Q 0*∏ t ∈ univ.erase (0 : Fin 5), a t^(2-min v 2)).totalDegree
    g+2=l+3*min v 2 ∧ h+5*min v 2=g+8 ∧ h+2*min v 2=l+6 := by
  intro h
  have triple := planeResidualCoordinateDegree (a ∘ I) (Q ∘ I) (θ ∘ I) N L g (min v 2) (2-min v 2)
    nDeg lDeg (fun i => line _) (fun i => live _) (fun i => member _) (fun i => root _) 0
  simp only [Function.comp_apply,projected,Fintype.card_fin] at triple
  have full := planeResidualCoordinateDegree a Q θ N L g (min v 2) (2-min v 2) nDeg lDeg line live member root 0
  change h+_=_ at full
  simp only [Fintype.card_fin] at full
  omega


end
end SquareFreeQuintic
