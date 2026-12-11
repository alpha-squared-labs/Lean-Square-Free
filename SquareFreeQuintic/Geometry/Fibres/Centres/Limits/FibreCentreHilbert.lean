/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.SurfaceCounting
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-! Degree filtration and jets at a translated centre. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree Finset
noncomputable section

variable {k : Type*} [Field k] {r : ℕ}

/-- Image of degree-at-most-`n` polynomials on the affine surface chart. -/
def fibreCentreHilbert (I : Ideal (MvPolynomial (Fin r) k)) (n : ℕ) : ℕ :=
  Module.finrank k ((totalSpace n).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- Maximal ideal of the origin in the ambient affine chart. -/
def fibreCentreOrigin (r : ℕ) (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin r) k) :=
  Ideal.span (Set.range X)

/-- The degree-j homogeneous component belongs to the jth power of the origin ideal. -/
theorem fibreCentreHomogeneousPower {k : Type*} [CommRing k] (p : MvPolynomial (Fin r) k) (j : ℕ) :
    homogeneousComponent j p ∈ fibreCentreOrigin r k ^ j := by
  apply (Ideal.mem_span_pow_iff_exists_isHomogeneous _ _).mpr
  let h := homogeneousComponent j p
  exact ⟨h.map C,(homogeneousComponent_isHomogeneous j p).map C,by rw [eval_map,eval₂_eta]⟩

/-- Over any coefficient ring, truncation in the normal coordinates is
spanned by polynomials of bounded degree. This also applies when the
coordinate on a line is kept as a parameter in the coefficient ring. -/
theorem fibreCentreJetSpan {k : Type*} [CommRing k] (I : Ideal (MvPolynomial (Fin r) k)) (n : ℕ) :
    let J := I ⊔ fibreCentreOrigin r k ^ n
    (restrictTotalDegree (Fin r) k n).map (Ideal.Quotient.mkₐ k J).toLinearMap = ⊤ := by
  classical
  intro J
  let q := Ideal.Quotient.mkₐ k J
  apply top_unique
  intro z _
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [←sum_homogeneousComponent p]
  change q (∑ j ∈ range (p.totalDegree+1), homogeneousComponent j p) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  by_cases small : j≤n
  · exact ⟨_,(mem_restrictTotalDegree _ _ _).mpr ((homogeneousComponent_isHomogeneous j p).totalDegree_le.trans small),rfl⟩
  · have mem : homogeneousComponent j p∈J :=
      Ideal.mem_sup_right ((Ideal.pow_le_pow_right (by omega : n≤j)) (fibreCentreHomogeneousPower p j))
    have zero : q (homogeneousComponent j p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    rw [zero]
    exact Submodule.zero_mem _

/-- Every jet modulo the `n`th power of the centre ideal has a representative
of degree at most `n`, even after imposing the equations of the component. -/
theorem fibreCentreJetRank (I : Ideal (MvPolynomial (Fin r) k)) (n : ℕ) :
    let J := I ⊔ fibreCentreOrigin r k ^ n
    fibreCentreHilbert J n = Module.finrank k (MvPolynomial (Fin r) k ⧸ J) := by
  intro J
  have eqn : (totalSpace n : Submodule k (MvPolynomial (Fin r) k)) = restrictTotalDegree (Fin r) k n := by
    ext p; rw [mem_totalSpace,mem_restrictTotalDegree]
  rw [fibreCentreHilbert,eqn,fibreCentreJetSpan I n,finrank_top]

/-- A surviving degree-`d` element whose order at the origin is at least
`d+1` forces a deficit of at least the full degree-`n` Hilbert function in
the jets of order `(d+1)n`. This works on each integral component. -/
theorem fibreCentreJetDeficit (I : Ideal (MvPolynomial (Fin r) k)) [I.IsPrime]
    (p : MvPolynomial (Fin r) k) (d : ℕ) (degree : p.totalDegree≤d) (nonzero : p∉I)
    (high : p∈I ⊔ fibreCentreOrigin r k^(d+1)) (n : ℕ) :
    let T := (d+1)*n
    Module.finrank k (MvPolynomial (Fin r) k ⧸ (I ⊔ fibreCentreOrigin r k^T)) +
      fibreCentreHilbert I n ≤ fibreCentreHilbert I T := by
  classical
  intro T
  let m := fibreCentreOrigin r k
  let J := I ⊔ m^T
  obtain ⟨a,ha,b,hb,eqn⟩ := Submodule.mem_sup.mp high
  have equal : Ideal.Quotient.mk I p = Ideal.Quotient.mk I b := by
    rw [←eqn,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
  have power : p^n-b^n∈I := Ideal.Quotient.eq.mp (by simpa only [map_pow] using congrArg (·^n) equal)
  have bpower : b^n∈m^T := by rw [show T=(d+1)*n from rfl,pow_mul]; exact Ideal.pow_mem_pow hb n
  have hpJ : p^n∈J := Submodule.mem_sup.mpr ⟨_,power,_,bpower,sub_add_cancel ..⟩
  have hd : (p^n).totalDegree≤d*n := (totalDegree_pow _ _).trans (by simpa [mul_comm] using Nat.mul_le_mul_right n degree)
  have ht : (p^n).totalDegree+n≤T := (Nat.add_le_add_right hd _).trans_eq (by simp [T,Nat.add_mul])
  have nzero : p^n∉I := fun z => nonzero (Ideal.IsPrime.mem_of_pow_mem inferInstance _ z)
  have cut := proper_cut_hilbert_inequality I (p^n) nzero T (by omega)
  have comp := quotient_hilbert_le (I ⊔ Ideal.span {p^n}) J
    (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ))) T
  let := totalSpace_finite (n := r) (K := k) (T-(p^n).totalDegree)
  have incl : (totalSpace n : Submodule k (MvPolynomial (Fin r) k)) ≤ totalSpace (T-(p^n).totalDegree) :=
    fun _ h => mem_totalSpace.mpr ((mem_totalSpace.mp h).trans (by omega))
  have lower := Submodule.finrank_mono (Submodule.map_mono (f := (Ideal.Quotient.mkₐ k I).toLinearMap) incl)
  rw [←fibreCentreJetRank I T]
  exact (Nat.add_le_add comp lower).trans cut

end
end SquareFreeQuintic
