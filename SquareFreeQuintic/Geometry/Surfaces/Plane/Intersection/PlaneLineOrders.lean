/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBaseIdeals
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

/-- At a point of a coordinate line, a surjective restriction with
kernel (a) identifies its plane intersection length with the actual
root order of the nonzero polynomial restricted to that line. -/
theorem planeLineIntersectionOrder {k R S : Type*} [Field k] [CommRing R] [CommRing S] [IsDomain S]
    [Algebra k[X] S] (x : k) (P : Ideal k[X]) [P.IsPrime] [IsLocalization.AtPrime S P]
    (point : P=Ideal.span {X-C x}) (res : R →+* S) (onto : Function.Surjective res)
    (a f : R) (kernel : RingHom.ker res=Ideal.span {a})
    (L : k[X]) (live : L≠0) (onLine : res f=algebraMap k[X] S L) :
    planeLocalIntersection a f = (L.rootMultiplicity x : ℕ∞) := by
  let ι := algebraMap k[X] S
  have notBot : P≠⊥ := by
    rw [point]; exact fun eq => X_sub_C_ne_zero x (Ideal.span_singleton_eq_bot.mp eq)
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] notBot S
  obtain ⟨q,factor,primitive⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd L live x
  have unit : IsUnit (ι q) := (IsLocalization.AtPrime.isUnit_to_map_iff S P q).mpr (by
    change q ∉ P; rw [point,Ideal.mem_span_singleton]; exact primitive)
  have maxEq : Ideal.span {ι (X-C x)}=IsLocalRing.maximalIdeal S := by
    have eq := IsLocalization.AtPrime.map_eq_maximalIdeal P S
    rw [point,Ideal.map_span,Set.image_singleton] at eq
    exact eq
  have cut : Ideal.span {res f}=IsLocalRing.maximalIdeal S ^ L.rootMultiplicity x := by
    have image := congrArg ι factor
    rw [map_mul,map_pow] at image
    change res f=ι L at onLine
    rw [onLine,image,Ideal.span_singleton_mul_right_unit unit,← Ideal.span_singleton_pow,maxEq]
  have pull : (Ideal.span {res f}).comap res = Ideal.span {a,f} := by
    rw [← show Ideal.map res (Ideal.span {f})=Ideal.span {res f} by rw [Ideal.map_span,Set.image_singleton],
      Ideal.comap_map_of_surjective res onto,← RingHom.ker_eq_comap_bot,kernel,Ideal.span_insert,sup_comm]
  unfold planeLocalIntersection
  rw [Module.length_quotient,← pull,Ideal.coheight_comap_of_surjective res onto,cut]
  exact IsDiscreteValuationRing.coheight_pow_maximalIdeal S _

/-- Compute the intersection in the actual affine plane local ring at
(x,r(x)). Restriction to the graph of r is constructed by localizing
polynomial evaluation. Linear r gives any nonvertical coordinate line. -/
theorem planeAffineLineIntersectionOrder {k : Type*} [Field k] (x : k) (r : k[X]) (f : k[X][X])
    (live : f.eval r≠0) :
    let P := RingHom.ker (evalRingHom x)
    let _ : P.IsPrime := RingHom.ker_isPrime _
    let J := P.comap (evalRingHom r)
    let A := Localization.AtPrime J
    planeLocalIntersection (algebraMap k[X][X] A (X-C r)) (algebraMap k[X][X] A f) =
      ((f.eval r).rootMultiplicity x : ℕ∞) := by
  intro P _ J A
  let φ := evalRingHom r
  let S := Localization.AtPrime P
  let res := Localization.localRingHom J P φ rfl
  have sur : Function.Surjective φ := fun z => ⟨C z,eval_C⟩
  have onto : Function.Surjective res := RingHom.surjective_localRingHom_of_surjective φ sur P
  have denom : Submonoid.map φ J.primeCompl = P.primeCompl :=
    Submonoid.map_comap_eq_of_surjective sur P.primeCompl
  have kernel : RingHom.ker res = Ideal.span {algebraMap k[X][X] A (X-C r)} := by
    have loc : RingHom.ker res = (RingHom.ker φ).map (algebraMap k[X][X] A) :=
      IsLocalization.ker_map S φ denom
    rw [loc,Polynomial.ker_evalRingHom,Ideal.map_span,Set.image_singleton]
  exact planeLineIntersectionOrder x P (Polynomial.ker_evalRingHom _) res onto _ _ kernel (f.eval r) live
    (Localization.localRingHom_to_map J P φ rfl f)

/-- On the first graph a transverse second line has intersection
length one at its crossing and zero at every other affine point. -/
theorem planeTransverseLineLength {k : Type*} [Field k] [DecidableEq k] (x t u : k)
    (r s : k[X]) (unit : u≠0) (lines : r-s=C u*(X-C t)) :
    let P := RingHom.ker (evalRingHom x)
    let _ : P.IsPrime := RingHom.ker_isPrime _
    let A := Localization.AtPrime (P.comap (evalRingHom r))
    planeLocalIntersection (algebraMap k[X][X] A (X-C r)) (algebraMap k[X][X] A (X-C s)) =
      (if x=t then 1 else 0 : ℕ∞) := by
  have evalLine : (X-C s).eval r = C u*(X-C t) := by simpa only [eval_sub,eval_X,eval_C] using lines
  have bound := planeAffineLineIntersectionOrder x r (X-C s)
    (by rw [evalLine]; exact mul_ne_zero (C_ne_zero.mpr unit) (X_sub_C_ne_zero t))
  simp only [evalLine,rootMultiplicity_C_mul unit,rootMultiplicity_X_sub_C] at bound
  intro P _ A
  by_cases incidence : x=t <;> simpa only [incidence,ite_true,ite_false,Nat.cast_one,Nat.cast_zero] using bound

/-- Sum the orders of the pointwise chosen Qⱼ on one coordinate line.
The choice at each of the four crossings must use the line passing
through it. All four losses of v come from the root multiplicities of
the restricted pencil itself. -/
theorem planeLineResidualOrders (L : ℂ[X]) (live : L≠0) (p : Fin 4 → ℂ)
    (distinct : Function.Injective p) (Q : Fin 4 → ℂ[X]) (c : Fin 4 → ℂ)
    (units : ∀ j, c j≠0) (v : ℕ) (root : ∀ j, (X-C (p j))^v*Q j=C (c j)*L)
    (points : Finset ℂ) (cover : ∀ x ∈ L.roots, x ∈ points) (cross : ∀ j, p j ∈ points)
    (choice : ℂ → Fin 4) (incident : ∀ j, choice (p j)=j) :
    (∑ x ∈ points, (Q (choice x)).rootMultiplicity x)+4*v=L.natDegree := by
  classical
  let corners := Finset.univ.image p
  have subset : corners ⊆ points := by
    rintro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact cross j
  have atPoint (x) :
      (Q (choice x)).rootMultiplicity x + (if x ∈ corners then v else 0) = L.rootMultiplicity x := by
    let j := choice x
    have nz : (X-C (p j))^v*Q j≠0 := by rw [root]; exact mul_ne_zero (C_ne_zero.mpr (units _)) live
    have eq := congrArg (rootMultiplicity x) (root j)
    rw [rootMultiplicity_mul nz,rootMultiplicity_C_mul (units _)] at eq
    by_cases hx : x ∈ corners
    · obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hx
      have same : x=p j := by dsimp [j]; rw [← hu,incident]
      rw [← same,rootMultiplicity_X_sub_C_pow] at eq
      simpa only [ite_eq_left hx,add_comm v] using eq
    · have diff : x≠p j := fun h => hx (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have zero : rootMultiplicity x ((X-C (p j))^v)=0 := rootMultiplicity_eq_zero (by
        change Polynomial.eval x _ ≠ 0
        simpa only [eval_pow,eval_sub,eval_X,eval_C] using pow_ne_zero v (sub_ne_zero.mpr diff))
      simpa only [zero,zero_add,ite_eq_right hx,add_zero] using eq
  have total := Finset.sum_congr (s₁ := points) rfl (fun x _ => atPoint x)
  have count : corners.card=4 := by simp [corners,Finset.card_image_of_injective _ distinct]
  have correction : (∑ x ∈ points, if x ∈ corners then v else 0)=4*v := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subset,Finset.sum_const,count]
    rfl
  rw [Finset.sum_add_distrib,correction] at total
  rw [← (IsAlgClosed.splits L).natDegree_eq_card_roots.symm]
  simpa only [← count_roots,Multiset.sum_count_eq_card cover] using total

end
end SquareFreeQuintic
