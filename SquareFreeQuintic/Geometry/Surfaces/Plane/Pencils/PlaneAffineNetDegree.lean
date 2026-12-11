/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezout
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Tactic

/-! Passing from bounded degree affine sections to local base algebras. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Submodule
noncomputable section
variable {k : Type*} [Field k]
private abbrev Ring₂ (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private abbrev bounded (k : Type*) [Field k] (n : ℕ) := restrictTotalDegree (Fin 2) k n

/-- The codimension of the bounded polynomial multiples of an affine net is
the full base-algebra dimension once the coefficient degree is at least 2d.
Two degree-d members with no intersection at infinity suffice. -/
theorem planeAffineNetCodimension {d n : ℕ} (W : Submodule k (MvPolynomial (Fin 2) k))
    (degree : W ≤ restrictTotalDegree (Fin 2) k d)
    (f g : MvPolynomial (Fin 2) k) (fw : f∈W) (gw : g∈W) (fn : f≠0)
    (df : f.totalDegree=d) (dg : g.totalDegree=d)
    (tops : IsRelPrime (homogeneousComponent d f) (homogeneousComponent d g)) (large : 2*d≤n) :
    let I := Ideal.span (W : Set (MvPolynomial (Fin 2) k))
    Module.Finite k (MvPolynomial (Fin 2) k ⧸ I) ∧
    Module.finrank k (restrictTotalDegree (Fin 2) k n * W : Submodule k _) +
      Module.finrank k (MvPolynomial (Fin 2) k ⧸ I) = Module.finrank k (restrictTotalDegree (Fin 2) k (n+d)) := by
  intro I
  let J := Ideal.span ({f,g} : Set (Ring₂ k))
  let row := bounded k n * W
  let ambient := bounded k (n+d)
  have degrees (x : Ring₂ k) (j : ℕ) : x∈bounded k j ↔ x.totalDegree≤j := mem_restrictTotalDegree _ _ _
  have inside : row≤ambient := Submodule.mul_le.mpr fun a ha b hb => (degrees _ _).mpr
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((degrees _ _).mp ha) ((degrees _ _).mp (degree hb))))
  have vanish : row ≤ I.restrictScalars k := Submodule.mul_le.mpr fun a _ b hb =>
    I.mul_mem_left a (Ideal.subset_span hb)
  have ji : J≤I := Ideal.span_mono (by rintro a (rfl|h); exact fw; exact (Set.mem_singleton_iff.mp h) ▸ gw)
  have reduce (p : Ring₂ k) : ∃ q ∈ bounded k n,p-q∈J := by
    obtain ⟨q,hq,eqn⟩ := planeAffinePairRepresentatives (g := g) fn (by rw [df,dg]; exact tops) p
    refine ⟨q,(degrees _ _).mpr (hq.trans ?_),eqn⟩
    omega
  have modPair (p : Ring₂ k) (mem : p∈I) : ∀ r : Ring₂ k, ∃ q ∈ row,r*p-q∈J := by
    induction mem using Submodule.span_induction with
    | mem p hp =>
      intro r
      obtain ⟨a,ha,eqn⟩ := reduce r
      exact ⟨a*p,mul_mem_mul ha hp,by rw [←sub_mul]; exact J.mul_mem_right _ eqn⟩
    | zero => exact fun r => ⟨0,zero_mem _,by simp⟩
    | add p q _ _ ih jh =>
      intro r
      obtain ⟨a,ha,pa⟩ := ih r
      obtain ⟨b,hb,qb⟩ := jh r
      exact ⟨a+b,row.add_mem ha hb,by convert J.add_mem pa qb using 1; ring⟩
    | smul a p _ ih =>
      intro r
      simpa only [smul_eq_mul,mul_assoc] using ih (r*a)
  have exactPiece (p : Ring₂ k) (boundedP : p∈ambient) (zero : p∈I) : p∈row := by
    obtain ⟨q,hq,hpq⟩ := modPair p zero 1
    rw [one_mul] at hpq
    have limit : (p-q).totalDegree≤n+d := (degrees _ _).mp (ambient.sub_mem boundedP (inside hq))
    have live : homogeneousComponent d f≠0 := df ▸ planeTopFormNeZero fn
    obtain ⟨a,b,da,db,rep⟩ := planeBoundedPairRepresentation (n-d) df.le dg.le live tops
      (by omega : (p-q).totalDegree≤n-d+d+d) hpq
    have sub : p-q∈row := rep ▸ row.add_mem (mul_mem_mul ((degrees _ _).mpr (by omega : a.totalDegree≤n)) fw)
      (mul_mem_mul ((degrees _ _).mpr (by omega : b.totalDegree≤n)) gw)
    simpa only [sub_add_cancel] using row.add_mem sub hq
  let Q := (Ideal.Quotient.mkₐ k I).toLinearMap.comp ambient.subtype
  have onto : Function.Surjective Q := by
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,hq,eqn⟩ := reduce p
    refine ⟨⟨q,(degrees _ _).mpr (((degrees _ _).mp hq).trans (Nat.le_add_right ..))⟩,?_⟩
    apply Eq.symm
    exact (Ideal.Quotient.eq.mpr (ji eqn))
  let _ := Module.Finite.of_surjective Q onto
  have ker : Q.ker.map ambient.subtype = row := by
    apply le_antisymm
    · rintro _ ⟨p,hp,rfl⟩
      exact exactPiece p p.property (Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hp))
    · intro p hp
      exact ⟨⟨p,inside hp⟩,LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (vanish hp)),rfl⟩
  refine ⟨inferInstance,?_⟩
  have rank := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,
    (Submodule.equivMapOfInjective ambient.subtype ambient.injective_subtype Q.ker).finrank_eq,ker] at rank
  exact (Nat.add_comm ..).trans rank

end
end SquareFreeQuintic
