/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneIntersectionDegree
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutFiltration
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Tactic

/-! Affine plane Bézout in a chart containing all intersections. The
degree filtration computes the dimension of the entire quotient, so
multiplicities enter before passing to its individual local rings. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section

private abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private abbrev Piece (k : Type*) [Field k] := restrictTotalDegree (Fin 2) k

private theorem twicePieceDimension (k : Type*) [Field k] (n : ℕ) :
    2 * Module.finrank k (Piece k n) = (n+2)*(n+1) := by
  rw [Piece,TauCeti.finrank_restrictTotalDegree,Fintype.card_fin,Nat.mul_comm]
  simpa using Nat.choose_succ_right_eq (n+2) 1

variable {k : Type*} [Field k]

private def pairImage (f g : Plane k) (n : ℕ) :=
  (Piece k n).map (Ideal.Quotient.mkₐ k (Ideal.span ({f,g} : Set (Plane k)))).toLinearMap

private theorem pairImageDimension {f g : Plane k} (hf : f ≠ 0) (proper : IsRelPrime f g)
    (r : ℕ) :
    let dim := Module.finrank k (pairImage f g (r+f.totalDegree+g.totalDegree))
    dim ≤ f.totalDegree*g.totalDegree ∧
      (IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g) →
       dim = f.totalDegree*g.totalDegree) := by
  intro dim
  classical
  let d := f.totalDegree
  let e := g.totalDegree
  let I := Ideal.span ({f,g} : Set (Plane k))
  let Q := (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (Piece k (r+d+e))
  let A := Piece k (r+e)
  let B := Piece k (r+d)
  have bound {t} (p : Piece k t) := (mem_restrictTotalDegree _ _ _).mp p.property
  have inside {p : Plane k} {t : ℕ} := (mem_restrictTotalDegree (Fin 2) t p).mpr
  let T : (A × B) →ₗ[k] Piece k (r+d+e) := {
    toFun := fun x => ⟨x.1.val*f+x.2.val*g,inside ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by have := bound x.1; dsimp [d,e] at *; omega))
              ((totalDegree_mul _ _).trans (by have := bound x.2; dsimp [d,e] at *; omega))))⟩
    map_add' := fun x y => by apply Subtype.ext; change (_+_)*f+(_+_)*g = _; dsimp; ring
    map_smul' := fun c x => by apply Subtype.ext; dsimp; simp [smul_add] }
  let U : Piece k r →ₗ[k] (A × B) := {
    toFun := fun c => (⟨-(c.val*g),inside (by
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_right (bound c) _))⟩,
      ⟨c.val*f,inside ((totalDegree_mul _ _).trans (Nat.add_le_add_right (bound c) _))⟩)
    map_add' := fun x y => by apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
    map_smul' := fun t x => by apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> simp }
  have inj : Function.Injective U := by
    intro x y eqn
    exact Subtype.ext (mul_right_cancel₀ hf (congrArg (fun z : A × B => z.2.val) eqn))
  have kerT : T.ker = U.range := by
    ext x
    constructor
    · intro hx
      have zero : x.1.val*f+x.2.val*g = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      have div : f ∣ g*x.2.val := ⟨-x.1.val,by linear_combination zero⟩
      obtain ⟨c,hc⟩ := proper.dvd_of_dvd_mul_left div
      have dc : c.totalDegree ≤ r := by
        by_cases cn : c = 0
        · simp [cn]
        have h := bound x.2
        rw [hc,totalDegree_mul_of_isDomain hf cn] at h
        dsimp only [d] at h; omega
      refine ⟨⟨c,inside dc⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · apply mul_right_cancel₀ hf
        change -(c*g)*f = x.1.val*f
        rw [hc] at zero
        linear_combination -zero
      · change c*f = x.2.val
        rw [hc,mul_comm]
    · rintro ⟨c,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change -(c.val*g)*f+(c.val*f)*g = 0
      ring
  have included : T.range ≤ Q.ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩)
  have rankT := T.finrank_range_add_finrank_ker
  have rankQ := Q.finrank_range_add_finrank_ker
  rw [kerT,LinearMap.finrank_range_of_inj inj,Module.finrank_prod] at rankT
  have rangeQ : Q.range = pairImage f g (r+d+e) := LinearMap.range_domRestrict ..
  rw [rangeQ] at rankQ
  change dim + Module.finrank k Q.ker = Module.finrank k (Piece k (r+d+e)) at rankQ
  change Module.finrank k T.range + Module.finrank k (Piece k r) =
    Module.finrank k (Piece k (r+e)) + Module.finrank k (Piece k (r+d)) at rankT
  have hilbert : dim + Module.finrank k Q.ker = d*e + Module.finrank k T.range := by
    nlinarith only [rankT,rankQ,twicePieceDimension k r,twicePieceDimension k (r+e),
      twicePieceDimension k (r+d),twicePieceDimension k (r+d+e)]
  constructor
  · have mono : Module.finrank k T.range ≤ Module.finrank k Q.ker := Submodule.finrank_mono included
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left mono dim).trans hilbert.le)
  · intro rel
    have kerQ : Q.ker = T.range := le_antisymm (by
      intro x hx
      have mem : x.val ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hx)
      obtain ⟨a,b,da,db,eqn⟩ := planeBoundedPairRepresentation r le_rfl le_rfl (planeTopFormNeZero hf)
        rel (bound x) mem
      exact ⟨(⟨a,inside da⟩,⟨b,inside db⟩),Subtype.ext eqn⟩) included
    rw [kerQ] at hilbert
    exact Nat.add_right_cancel hilbert

/-- All affine intersections of a proper pair together have length at
most the product of the degrees, even when there are points at infinity. -/
theorem planeAffineBezoutBound {f g : MvPolynomial (Fin 2) k} (hf : f ≠ 0) (proper : IsRelPrime f g) :
    let A := MvPolynomial (Fin 2) k ⧸ Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k))
    Module.Finite k A ∧ Module.finrank k A ≤ f.totalDegree*g.totalDegree := by
  classical
  intro A
  let V (r : ℕ) := pairImage f g (r+f.totalDegree+g.totalDegree)
  let rank (r : ℕ) := Module.finrank k (V r)
  have bounded : BddAbove (Set.range rank) := ⟨f.totalDegree*g.totalDegree,by rintro _ ⟨r,rfl⟩; exact (pairImageDimension hf proper r).1⟩
  obtain ⟨s,hs⟩ := Nat.sSup_mem (Set.range_nonempty rank) bounded
  have finite (r : ℕ) : Module.Finite k (V r) := Module.Finite.map _ _
  have stable (r : ℕ) : V s = V (s+r) := by
    let _ := finite (s+r)
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.map_mono
      intro p hp
      exact (mem_restrictTotalDegree _ _ _).mpr (by
        have h := (mem_restrictTotalDegree _ _ _).mp hp
        omega)
    · change rank (s+r) ≤ rank s
      rw [hs]
      exact le_csSup bounded ⟨_,rfl⟩
  have full : V s = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [stable p.totalDegree]
    exact ⟨p,(mem_restrictTotalDegree _ _ _).mpr (by omega),rfl⟩
  have onto : Function.Surjective (V s).subtype := fun x =>
    ⟨⟨x,by rw [full]; trivial⟩,rfl⟩
  let _ := finite s
  let _ := Module.Finite.of_surjective (V s).subtype onto
  refine ⟨inferInstance,?_⟩
  have h := (pairImageDimension hf proper s).1
  change Module.finrank k (V s) ≤ _ at h
  rw [full,finrank_top] at h
  exact h

/-- Two plane curves whose leading binary forms are relatively prime
have a finite intersection algebra of dimension the product of their degrees. -/
theorem planeAffineBezout {f g : MvPolynomial (Fin 2) k} (hf : f ≠ 0)
    (rel : IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)) :
    let A := MvPolynomial (Fin 2) k ⧸ Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k))
    Module.Finite k A ∧ Module.finrank k A = f.totalDegree*g.totalDegree := by
  intro A
  have proper := planeRelPrimeOfTopForms hf rel
  obtain ⟨finite,upper⟩ := planeAffineBezoutBound hf proper
  let _ := finite
  refine ⟨finite,le_antisymm upper ?_⟩
  rw [← (pairImageDimension hf proper 0).2 rel]
  exact Submodule.finrank_le _

/-- Every residue class modulo a pair with coprime forms at infinity has
a representative of degree at most the sum of the two degrees. -/
theorem planeAffinePairRepresentatives {f g : MvPolynomial (Fin 2) k} (live : f≠0)
    (tops : IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g))
    (p : MvPolynomial (Fin 2) k) : ∃ q, q.totalDegree≤f.totalDegree+g.totalDegree ∧
      p-q∈Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k)) := by
  let I := Ideal.span ({f,g} : Set (Plane k))
  let A := Plane k ⧸ I
  obtain ⟨finite,rank⟩ := planeAffineBezout live tops
  let U := pairImage f g (f.totalDegree+g.totalDegree)
  have dim : Module.finrank k U=f.totalDegree*g.totalDegree := by
    dsimp only [U]
    have le := (pairImageDimension live (planeRelPrimeOfTopForms live tops) 0).2 tops
    change Module.finrank k (pairImage f g (0+f.totalDegree+g.totalDegree))=_ at le
    rw [show 0+f.totalDegree+g.totalDegree=f.totalDegree+g.totalDegree by omega] at le
    exact le
  have sur : U=⊤ := Submodule.eq_top_of_finrank_eq (dim.trans rank.symm)
  have mem : (Ideal.Quotient.mk I p)∈U := sur ▸ Submodule.mem_top
  obtain ⟨q,bound,eqn⟩ := mem
  refine ⟨q,(mem_restrictTotalDegree _ _ _).mp bound,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,←show Ideal.Quotient.mk I q=Ideal.Quotient.mk I p from eqn,sub_self]

/-- Bézout with scheme multiplicities in the original plane local
rings, using a chart in which the two curves do not meet at infinity. -/
theorem planeBezoutLocalSum [IsAlgClosed k] {f g : MvPolynomial (Fin 2) k}
    (hf : f ≠ 0)
    (rel : IsRelPrime (homogeneousComponent f.totalDegree f) (homogeneousComponent g.totalDegree g)) :
    let I := Ideal.span ({f,g} : Set (MvPolynomial (Fin 2) k))
    ∃ pts : Finset (PrimeSpectrum (MvPolynomial (Fin 2) k ⧸ I)), (∀ p, p ∈ pts) ∧
      ((f.totalDegree*g.totalDegree : ℕ) : ℕ∞) = ∑ p ∈ pts,
        let S := Localization.AtPrime (p.asIdeal.comap (Ideal.Quotient.mk I))
        planeLocalIntersection (algebraMap _ S f) (algebraMap _ S g) := by
  obtain ⟨finite,dim⟩ := planeAffineBezout hf rel
  let _ := finite
  simpa only [← dim] using (planeAffinePairDegreeSum (k := k) f g)

end
end SquareFreeQuintic
