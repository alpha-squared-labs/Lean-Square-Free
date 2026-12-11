/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionLengths
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorSurface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- At a point of the plane where the other three coordinate lines are
units, the two selected residual forms generate the full base ideal.
This also covers a point lying on just one line, or off all five.
The first equality identifies the primitive pencil at the same point. -/
theorem planeCoordinateBaseIdeals {R : Type*} [CommRing R] (N L : R)
    (a θ Q : Fin 5 → R) (v m : ℕ) (i j : Fin 5) (ij : i≠j)
    (different : IsUnit (θ i-θ j)) (chart : ∀ k, k≠i → k≠j → IsUnit (a k))
    (root : ∀ k, a k^v*Q k=N-θ k*L) :
    let S := fun k => Q k * ∏ t ∈ univ.erase k, a t^m
    Ideal.span ({N,L} : Set R) = Ideal.span {a i^v*Q i,a j^v*Q j} ∧
      Ideal.span (Set.range S) = Ideal.span {a j^m*Q i,a i^m*Q j} ∧
      Ideal.span (Set.range S) = Ideal.span {S i,S j} := by
  intro S
  let P := Ideal.span ({a i^v*Q i,a j^v*Q j} : Set R)
  have pi : a i^v*Q i ∈ P := Ideal.mem_span_pair.mpr ⟨1,0,by ring⟩
  have pj : a j^v*Q j ∈ P := Ideal.mem_span_pair.mpr ⟨0,1,by ring⟩
  have lm : L ∈ P := by
    apply (P.unit_mul_mem_iff_mem different).mp
    convert P.sub_mem pj pi using 1
    rw [root i,root j]; ring
  have nm : N ∈ P := by
    convert P.add_mem pi (P.mul_mem_left (θ i) lm) using 1
    rw [root i]; ring
  have small (k) : a k^v*Q k ∈ P := root k ▸ P.sub_mem nm (P.mul_mem_left (θ k) lm)
  have pair_le (a b : R) (T : Ideal R) (ha : a ∈ T) (hb : b ∈ T) :
      Ideal.span {a,b} ≤ T := by
    apply Ideal.span_le.mpr
    rintro t (rfl | ht)
    · exact ha
    · exact (Set.mem_singleton_iff.mp ht) ▸ hb
  constructor
  · apply le_antisymm (pair_le _ _ _ nm lm)
    apply pair_le
    · rw [root]; exact Ideal.mem_span_pair.mpr ⟨1,-θ i,by ring⟩
    · rw [root]; exact Ideal.mem_span_pair.mpr ⟨1,-θ j,by ring⟩
  let M := Ideal.span ({a j^m*Q i,a i^m*Q j} : Set R)
  let H := (univ.erase i).erase j
  have units : IsUnit (∏ t ∈ H, a t^m) := IsUnit.prod_iff.mpr (fun t ht => (chart t
    (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1).pow _)
  have factor (u w : Fin 5) (ne : w≠u) :
      S u = (∏ t ∈ (univ.erase u).erase w, a t^m)*(a w^m*Q u) := by
    dsimp only [S]; rw [← prod_erase_mul _ _ (mem_erase_of_ne_of_mem ne (mem_univ _))]; ring
  have one := factor i j ij.symm
  have two := factor j i ij
  have swap : (univ.erase j).erase i = (univ.erase i).erase j := by ext t; simp [and_comm]
  rw [swap] at two
  have mi : a j^m*Q i ∈ M := Ideal.mem_span_pair.mpr ⟨1,0,by ring⟩
  have mj : a i^m*Q j ∈ M := Ideal.mem_span_pair.mpr ⟨0,1,by ring⟩
  have equal : Ideal.span (Set.range S)=M := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases ki : k=i
      · subst k; rw [one]; exact M.mul_mem_left _ mi
      by_cases kj : k=j
      · subst k; rw [two]; exact M.mul_mem_left _ mj
      obtain ⟨b,c,eq⟩ := Ideal.mem_span_pair.mp (small k)
      apply (M.unit_mul_mem_iff_mem ((chart k ki kj).pow v)).mp
      have fi := factor k i (Ne.symm ki)
      rw [← prod_erase_mul _ _ (mem_erase_of_ne_of_mem ij.symm (mem_erase_of_ne_of_mem (Ne.symm kj) (mem_univ j)))] at fi
      let u := ∏ t ∈ ((univ.erase k).erase i).erase j, a t^m
      have rep : a k^v*S k = (u*a i^m*b*a i^v)*(a j^m*Q i)+(u*a j^m*c*a j^v)*(a i^m*Q j) := by
        dsimp only [u]; rw [fi]; linear_combination -(∏ t ∈ ((univ.erase k).erase i).erase j, a t^m)*a i^m*a j^m*eq
      exact rep ▸ M.add_mem (M.mul_mem_left _ mi) (M.mul_mem_left _ mj)
    · apply pair_le
      · apply ((Ideal.span (Set.range S)).unit_mul_mem_iff_mem units).mp
        rw [← one]; exact Ideal.subset_span ⟨i,rfl⟩
      · apply ((Ideal.span (Set.range S)).unit_mul_mem_iff_mem units).mp
        rw [← two]; exact Ideal.subset_span ⟨j,rfl⟩
  refine ⟨equal,equal.trans ?_⟩
  rw [one,two]
  change Ideal.span {_ , _} = Ideal.span {_ , _}
  dsimp only [H] at units
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_singleton_mul_left_unit units,Ideal.span_singleton_mul_left_unit units]


/-- The small-multiplicity difference of the full five-generated
residual ideal and (N,L), at a point on at most two coordinate lines. -/
theorem planeSmallLocalBaseChange {R : Type*} [CommRing R] [DecompositionMonoid R] (N L : R)
    (a θ Q : Fin 5 → R) (v : ℕ) (i j : Fin 5) (ij : i≠j)
    (different : IsUnit (θ i-θ j)) (chart : ∀ k, k≠i → k≠j → IsUnit (a k))
    (root : ∀ k, a k^v*Q k=N-θ k*L)
    (xy : IsRelPrime (a i) (a j)) (xq : IsRelPrime (a i) (Q i)) (xt : IsRelPrime (a i) (Q j))
    (yq : IsRelPrime (a j) (Q i)) (yt : IsRelPrime (a j) (Q j)) (qt : IsRelPrime (Q i) (Q j)) :
    let m := 2-v
    let S := fun k => Q k * ∏ t ∈ univ.erase k, a t^m
    Module.length R (R ⧸ Ideal.span (Set.range S)) +
      v • (planeLocalIntersection (a j) (Q i)+planeLocalIntersection (a i) (Q j)) +
      (v*v) • planeLocalIntersection (a i) (a j) =
    planeLocalIntersection N L +
      m • (planeLocalIntersection (a i) (Q i)+planeLocalIntersection (a j) (Q j)) +
      (m*m) • planeLocalIntersection (a i) (a j) := by
  intro m S
  obtain ⟨pencil,residual,_⟩ := planeCoordinateBaseIdeals N L a θ Q v m i j ij different chart root
  let len (I : Ideal R) := Module.length R (R ⧸ I)
  have left : len (Ideal.span (Set.range S)) = planeLocalIntersection _ _ := congrArg len residual
  have right : planeLocalIntersection N L = planeLocalIntersection _ _ := congrArg len pencil
  change len _ + _ + _ = _; rw [left,right]
  exact planeTwoLineBaseChange _ _ _ _ _ _ xy xq xt yq yt qt

/-- For v≥2 the five equations have had aᵢ² divided out.
Restricting L to x=0 and y=0 identifies the two local lengths,
including the correction four at a transverse crossing. -/
theorem planeHighLocalBaseLoss {R : Type*} [CommRing R] [DecompositionMonoid R] (N L : R)
    (a θ Q : Fin 5 → R) (i j : Fin 5) (ij : i≠j) (different : IsUnit (θ i-θ j))
    (chart : ∀ k, k≠i → k≠j → IsUnit (a k)) (root : ∀ k, a k^2*Q k=N-θ k*L)
    (xy : IsRelPrime (a i) (a j)) (xt : IsRelPrime (a i) (Q j))
    (yq : IsRelPrime (a j) (Q i)) (qt : IsRelPrime (Q i) (Q j)) :
    planeLocalIntersection N L + 4 • planeLocalIntersection (a i) (a j) =
      Module.length R (R ⧸ Ideal.span (Set.range Q)) +
      2 • planeLocalIntersection (a i) L + 2 • planeLocalIntersection (a j) L := by
  obtain ⟨pencil,residual,_⟩ := planeCoordinateBaseIdeals N L a θ Q 2 0 i j ij different chart root
  simp only [pow_zero,Finset.prod_const_one,mul_one,one_mul] at residual
  let len (I : Ideal R) := Module.length R (R ⧸ I)
  have pl : planeLocalIntersection N L = planeLocalIntersection _ _ := congrArg len pencil
  have res : len (Ideal.span (Set.range Q)) = planeLocalIntersection _ _ := congrArg len residual
  have line (u w : Fin 5) (unit : IsUnit (θ u-θ w)) :
      Ideal.span ({a u,L} : Set R)=Ideal.span {a u,a w^2*Q w} := by
    have ident : a w^2*Q w=(θ u-θ w)*L+a u*(a u*Q u) := by linear_combination root w-root u
    rw [ident,Ideal.span_pair_add_left_mul,Ideal.span_insert,Ideal.span_insert,Ideal.span_singleton_mul_left_unit unit]
  change _ = len _ + _ + _
  rw [pl,res]
  exact planeDoubleLinePencilLoss _ _ _ _ _ xy xt yq qt (line i j different)
    (line j i (by simpa only [neg_sub] using different.neg))

end
end SquareFreeQuintic
