/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalBlock
import all SquareFreeQuintic.Geometry.Curves.Parametrization.CurveParameterInterpolation
import all SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis

/-! The degree of the other parameter block from the diagonal Hilbert slope of its graph. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Submodule Finset
open scoped Pointwise
noncomputable section

private abbrev polySpace (k : ℕ) := degreeLE ℂ (k:WithBot ℕ)

private theorem inSpace {k : ℕ} {f : ℂ[X]} : f∈polySpace k ↔ f.natDegree≤k :=
  mem_degreeLE.trans natDegree_le_iff_degree_le.symm

private theorem spaceMul (a b : ℕ) : polySpace a*polySpace b=polySpace (a+b) := by
  classical
  refine le_antisymm (Submodule.mul_le.mpr fun f hf g hg => inSpace.mpr (natDegree_mul_le.trans
    (Nat.add_le_add (inSpace.mp hf) (inSpace.mp hg)))) ?_
  rw [polySpace,degreeLE_eq_span_X_pow]
  apply span_le.mpr
  intro f hx
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  have le : k≤a+b := by simpa only [mem_range,Nat.lt_succ_iff] using hk
  let j := min a k
  have split : k=j+(k-j) := by dsimp [j]; omega
  rw [show (X:ℂ[X])^k=X^j*X^(k-j) from by rw [←pow_add,←split]]
  exact mul_mem_mul (inSpace.mpr (by rw [natDegree_X_pow]; exact min_le_left ..))
    (inSpace.mpr (by rw [natDegree_X_pow]; dsimp [j]; omega))

private theorem spaceZero : polySpace 0=1 := by
  ext p
  rw [inSpace,Submodule.mem_one]
  constructor
  · intro z
    exact ⟨p.coeff 0,(eq_C_of_natDegree_eq_zero (by omega)).symm⟩
  · rintro ⟨c,rfl⟩
    change (C c).natDegree≤0
    simp

/-- Once the first degree is large enough, products of the complete linear
system on the line with the other base-point-free block fill every coefficient
through degree m+n*h. The start may depend on the forms; the slope is exact. -/
theorem curvePolynomialGraphHilbert (a p : Fin 5 → ℂ[X]) (h : ℕ)
    (linear : span ℂ (Set.range a)=degreeLE ℂ 1) (bound : ∀ i,(p i).natDegree≤h)
    (full : ∃ i,(p i).natDegree=h ∧ p i≠0) (free : ∀ z : ℂ,∃ i,(p i).eval z≠0) :
    ∃ M : ℕ,∀ m≥M,∀ n,biHilbert a p m n=m+n*h+1 := by
  classical
  let V := span ℂ (Set.range p)
  obtain ⟨b,bez⟩ := parameterBezout p free
  let M := h+univ.sup (fun i => (b i).natDegree)
  have small : V≤polySpace h := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inSpace.mpr (bound i))
  obtain ⟨i,deg,nz⟩ := full
  have fill (m : ℕ) (large : M ≤ m) : polySpace m*V=polySpace (m+h) := by
    apply le_antisymm ((mul_le_mul' (le_refl _) small).trans_eq (spaceMul m h))
    intro f hf
    let r := f % p i
    let q := f / p i
    have div : p i*q+r=f := EuclideanDomain.div_add_mod _ _
    have rem : r.natDegree≤h := natDegree_le_iff_degree_le.mpr
      ((degree_mod_lt f nz).le.trans (degree_le_of_natDegree_le deg.le))
    have quo : q.natDegree ≤ m := by
      by_cases zero : q=0
      · simp [zero]
      have eqn : p i*q=f-r := eq_sub_of_add_eq div
      have le : (p i*q).natDegree ≤ m+h := eqn ▸ (natDegree_sub_le f r).trans (max_le (inSpace.mp hf) (by omega))
      rw [natDegree_mul nz zero,deg] at le
      omega
    have rest : r∈polySpace m*V := by
      rw [show r=(∑ j,p j*b j)*r by rw [bez,one_mul],Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have bj : (b j).natDegree≤univ.sup (fun k => (b k).natDegree) := le_sup (f := fun k => (b k).natDegree) (mem_univ j)
      have size : (b j*r).natDegree ≤ m := natDegree_mul_le.trans (by dsimp [M] at large; omega)
      rw [mul_assoc,mul_comm (p j) (b j*r)]
      exact mul_mem_mul (inSpace.mpr size) (subset_span (Set.mem_range_self j))
    rw [←div,mul_comm (p i)]
    exact add_mem (mul_mem_mul (inSpace.mpr quo) (subset_span (Set.mem_range_self i))) rest
  have powers (m) : (span ℂ (Set.range a))^m=polySpace m := by
    induction m with
    | zero => rw [pow_zero,spaceZero]
    | succ m ih => rw [pow_succ,ih,linear]; exact spaceMul m 1
  refine ⟨M,fun m large n => ?_⟩
  have sections (j) : polySpace m*V^j=polySpace (m+j*h) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←mul_assoc,ih,fill _ (large.trans (Nat.le_add_right ..)),Nat.succ_mul,Nat.add_assoc]
  rw [biHilbert,biMonomialSpanPowers,powers]
  change Module.finrank ℂ (polySpace m*V^n : Submodule ℂ ℂ[X])=_
  rw [sections,polySpace,←degreeLT_succ_eq_degreeLE]
  simpa only [Module.finrank_fin_fun] using (degreeLTEquiv ℂ (m+n*h+1)).finrank_eq

/-- Compare the exact polynomial Hilbert count with the actual branch after
the two invertible basis changes. The diagonal slope sees the sum of both
mixed degrees. -/
theorem curveGraphDegree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (right : Bool) (U V : Matrix (Fin 5) (Fin 5) ℂ)
    (unitU : IsUnit U.det) (unitV : IsUnit V.det) (t : K) (tr : Transcendental ℂ t)
    (a p : Fin 5 → ℂ[X]) (h : ℕ) (linear : span ℂ (Set.range a)=degreeLE ℂ 1)
    (bound : ∀ i,(p i).natDegree≤h) (full : ∃ i,(p i).natDegree=h ∧ p i≠0) (free : ∀ z : ℂ,∃ i,(p i).eval z≠0)
    (u v : K) (nu : u≠0) (nv : v≠0)
    (ha : ∀ i,aeval t (a i)=u*((U.map (algebraMap ℂ K)).mulVec (if right then D.b else D.a)) i)
    (hb : ∀ i,aeval t (p i)=v*((V.map (algebraMap ℂ K)).mulVec (if !right then D.b else D.a)) i) :
    d 0+d 1=1+h := by
  open Filter Topology in
  have values (k) : biHilbert a p k k=biHilbert D.a D.b k k := by
    rw [biHilbertScaledImage _ (transcendental_iff_injective.mp tr) _ _ _ _ u v nu nv ha hb,
      biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,spanMatrixRows U unitU,spanMatrixRows V unitV]
    cases right
    · rfl
    · change Module.finrank ℂ (span ℂ (Set.range D.b)^k*span ℂ (Set.range D.a)^k : Submodule ℂ K)=_
      rw [mul_comm (span ℂ (Set.range D.b)^k)]
  obtain ⟨M,rows⟩ := curvePolynomialGraphHilbert a p h linear bound full free
  have hilbertLimit : Filter.Tendsto (fun k : ℕ => (biHilbert D.a D.b k k:ℝ)/(k:ℝ))
      Filter.atTop (nhds ((d 0:ℝ)+d 1)) := by simpa [mixedVolume,Finset.sum_range_succ] using mixed 1 1 one_pos one_pos
  have inv : Filter.Tendsto (fun k : ℕ => (k:ℝ)⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have model : Filter.Tendsto (fun k : ℕ => (biHilbert D.a D.b k k:ℝ)/(k:ℝ))
      Filter.atTop (nhds (1+(h:ℝ))) := by
    apply Filter.Tendsto.congr' _ (show Filter.Tendsto (fun k : ℕ => 1+(h:ℝ)+(k:ℝ)⁻¹) _ _ from by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1+(h:ℝ)))).add inv)
    filter_upwards [Filter.eventually_ge_atTop M,Filter.eventually_gt_atTop (0:ℕ)] with k large pos
    rw [←values,rows _ large k]
    push_cast
    field_simp [show (k:ℝ)≠0 by exact_mod_cast pos.ne']
  exact_mod_cast tendsto_nhds_unique hilbertLimit model

end
end SquareFreeQuintic
