/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterJets
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic

/-! The high bidegree pieces of the actual product ideal and their Hilbert defects. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
open scoped Pointwise
noncomputable section
local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "w" => diagonalParameterWeights
local notation "Box" => diagonalParameterBox ℂ

private theorem boxProduct (p q a b : ℕ) : Box p q * Box a b ≤ Box (p+a) (q+b) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  exact (show x.IsWeightedHomogeneous w (p,q) from hx).mul (show y.IsWeightedHomogeneous w (a,b) from hy)

/-- The span of the genuine products of the two homogeneous coordinate systems. -/
def diagonalParameterProducts (θ A B : Fin 5 → ℂ) (l s : ℕ) : Submodule ℂ R₄ :=
  let P := diagonalParameterForms θ A B
  (Submodule.span ℂ (Set.range (surfaceClearedRatios P.1 P.2)))^l *
    (Submodule.span ℂ (Set.range (surfaceClearedRatios (fun i => P.2 i^2) P.1)))^s

private theorem generatorDegrees (θ A B : Fin 5 → ℂ) (l s : ℕ) :
    let P := diagonalParameterForms θ A B
    let Z := (Set.range (surfaceClearedRatios P.1 P.2))^l *
      (Set.range (surfaceClearedRatios (fun i => P.2 i^2) P.1))^s
    ∀ z∈Z, IsWeightedHomogeneous w z (l+4*s,4*l+2*s) := by
  intro P Z
  have xn := isWeightedHomogeneous_X (R := ℂ) w
  have qh (i) : (P.1 i).IsWeightedHomogeneous w (1,0) := (xn 0).sub ((xn 1).C_mul (θ i))
  have uh (i) : (P.2 i).IsWeightedHomogeneous w (0,1) := ((xn 2).C_mul (A i)).add ((xn 3).C_mul (B i))
  have omitFactor (v : Fin 5 → R₄) (d : ℕ × ℕ) (hom : ∀ i,(v i).IsWeightedHomogeneous w d) (i : Fin 5) :
      (∏ j ∈ univ.erase i,v j).IsWeightedHomogeneous w (4 • d) := by
    simpa using IsWeightedHomogeneous.prod (univ.erase i) v (fun _ => d) (fun j _ => hom j)
  have prodDeg (v : Fin 5 → R₄) (d : ℕ × ℕ) (hom : ∀ i,(v i).IsWeightedHomogeneous w d)
      (n : ℕ) {z : R₄} (hz : z∈(Set.range v)^n) : z.IsWeightedHomogeneous w (n • d) := by
    obtain ⟨f,hf,rfl⟩ := Set.mem_pow_iff_prod.mp hz
    simpa using IsWeightedHomogeneous.prod univ f (fun _ => d) (fun i _ => by obtain ⟨j,e⟩ := hf i; exact e ▸ hom j)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have left := prodDeg _ _ (fun i => (qh i).mul (omitFactor _ _ uh i)) l hx
  have right := prodDeg _ _ (fun i => ((uh i).pow 2).mul (omitFactor _ _ qh i)) s hy
  convert left.mul right using 1
  ext <;> simp [Prod.smul_mk,Prod.mk_add_mk] <;> ring

private theorem idealPiece (Z : Set R₄) (p q a b : ℕ)
    (deg : ∀ z∈Z, IsWeightedHomogeneous w z (p,q)) {f : R₄} (mem : f∈Ideal.span Z)
    (hom : f.IsWeightedHomogeneous w (p+a,q+b)) : f∈Box a b * Submodule.span ℂ Z := by
  have gen : Z=Set.range (fun z : Z => z.val) := Subtype.range_coe.symm
  obtain ⟨c,eqn,h⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
    (fun z : Z => deg z z.property) (gen ▸ mem) (p+a,q+b)
  rw [hom.weightedHomogeneousComponent_same] at eqn
  rw [←eqn,Finsupp.sum]
  apply Submodule.sum_mem
  intro z _
  apply Submodule.mul_mem_mul _ (Submodule.subset_span z.property)
  intro d hd
  have e := h z d (mem_support_iff.mpr hd)
  exact add_right_cancel (b := (p,q)) (by simpa only [Prod.mk_add_mk,add_comm] using e)

/-- For fixed powers, after a sufficiently large common twist, the dimension
lost by the genuine product space is bounded by the five local lengths. -/
theorem diagonalParameterTwistedRank (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (det : ∀ i j,i≠j → A i*B j-A j*B i≠0) (l s : ℕ) :
    let p := l+4*s
    let q := 4*l+2*s
    ∃ M : ℕ,∀ a b,M≤a → M≤b →
      let H := Module.finrank ℂ (Box a b * diagonalParameterProducts θ A B l s)
      H≤(p+a+1)*(q+b+1) ∧ (p+a+1)*(q+b+1)≤H+5*(∑ i ∈ range (l+s),diagonalBaseThreshold l s i) := by
  classical
  intro p q
  let P := diagonalParameterForms θ A B
  let x := Set.range (surfaceClearedRatios P.1 P.2)
  let y := Set.range (surfaceClearedRatios (fun i => P.2 i^2) P.1)
  let Z := x^l*y^s
  let V := diagonalParameterProducts θ A B l s
  have powers (v : Set R₄) (k : ℕ) : (Ideal.span v)^k=Ideal.span (v^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Ideal.span_singleton_one.symm
    | succ k ih => rw [pow_succ,pow_succ v,ih,Ideal.span_mul_span]
  have I : diagonalSectionIdeal P.1 P.2 l s=Ideal.span Z := by
    simp only [diagonalSectionIdeal,Z,x,y,powers,Ideal.span_mul_span]
  have span : V=Submodule.span ℂ Z := by
    simp only [V,diagonalParameterProducts,Z,x,y,P,Submodule.span_pow,Submodule.span_mul_span]
  have generators := generatorDegrees θ A B l s
  have sub : V≤Box p q := by rw [span]; exact Submodule.span_le.mpr generators
  obtain ⟨M,post⟩ := diagonalSectionPostulation θ A B distinct det l s
  refine ⟨M,?_⟩
  intro a b ha hb H
  let S := Box (p+a) (q+b)
  let W := Box a b * V
  have toBox : W≤S := by
    simpa only [W,S,add_comm a p,add_comm b q] using (mul_le_mul_right sub (Box a b)).trans (boxProduct a b p q)
  let : Module.Finite ℂ W := Module.Finite.of_injective (Submodule.inclusion toBox) (Submodule.inclusion_injective _)
  have upper := Submodule.finrank_mono toBox
  change H≤Module.finrank ℂ (Box (p+a) (q+b)) at upper
  rw [diagonalParameterBoxRank] at upper
  have localIncl : S ⊓ (diagonalParameterConditions P.1 P.2 l s).restrictScalars ℂ ≤ W := by
    intro f hf
    have h := post (p+a) (q+b) (by omega) (by omega) f hf.2 hf.1
    rw [I] at h
    change f∈Box a b * V
    rw [span]
    exact idealPiece Z p q a b generators h hf.1
  have live (i) : A i≠0 ∨ B i≠0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    by_contra! hz
    exact det i j hj.symm (by simp [hz.1,hz.2])
  exact ⟨upper,(diagonalParameterConditionRank θ A B live l s (p+a) (q+b)).trans
    (Nat.add_le_add_right (Submodule.finrank_mono localIncl) _)⟩

end
end SquareFreeQuintic
