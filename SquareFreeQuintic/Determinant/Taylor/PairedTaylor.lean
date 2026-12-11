/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.WeightedTaylor
public import SquareFreeQuintic.Counting.Grids.DirectionCharts
public import SquareFreeQuintic.Determinant.Residues.IntegralDeterminant
import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section
open scoped Classical

/-- Centered variables in a conjugate prime-factor chart. The zeroth
coordinate is the common unit axis; the last variable is v with z = s v.
The coefficients of the section, box center, and s may all be parameters. -/
def pairedTaylorPolynomial {r : ℕ} {π : Type*} (θ : Fin (r+1) → ℂ)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ)) :
    MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
  let u : Fin (r+1) → MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
    Fin.cons 1 (fun i => C (center i)+X (some i))
  let z := C s*X none
  let y := fun i => (1-C (C (θ i))*z)*∏ j ∈ univ.erase i, (u j)^2
  eval₂ C (Sum.elim u y) P

/-- Clearing the same denominator in every cofactor coordinate multiplies
a section exactly by its B-th power. This identity is polynomial and uses
the actual incidence equation at each of the selected indices. -/
theorem pairedTaylorEvaluation {r : ℕ} {π : Type*} (θ : Fin (r+1) → ℂ)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (p : π → ℂ) (v : Option (Fin r) → ℂ) (u b : Fin (r+1) → ℂ) (A B : ℕ)
    (degree : ∀ m ∈ (map (eval p) P).support, (∑ i, m (.inl i)) = A ∧ (∑ i, m (.inr i)) = B)
    (axis : u 0 = 1) (offset : ∀ i, u i.succ = eval p (center i)+v (some i))
    (inc : ∀ i, (1-θ 0*(eval p s*v none))*(u i)^2*b i = 1-θ i*(eval p s*v none)) :
    let q := (1-θ 0*(eval p s*v none))*∏ j, (u j)^2
    eval v (map (eval p) (pairedTaylorPolynomial θ center s P)) =
      q^B*eval (Sum.elim u b) (map (eval p) P) := by
  intro q
  let φ := (eval v).comp (map (eval p))
  let U : Fin (r+1) → MvPolynomial (Option (Fin r)) (MvPolynomial π ℂ) :=
    Fin.cons 1 (fun i => C (center i)+X (some i))
  let Y := fun i => (1-C (C (θ i))*(C s*X none))*∏ j ∈ univ.erase i, (U j)^2
  have uu (i) : φ (U i) = u i := by
    cases i using Fin.cases with
    | zero => simp [U,φ,axis]
    | succ j => simp [U,φ,offset]
  have yy (i) : φ (Y i) = q*b i := by
    simp only [Y,map_mul,map_sub,map_one,map_prod,map_pow,uu]
    have const (j) : φ (C (C (θ j))) = θ j := by simp [φ]
    have time : φ (C s) = eval p s := by simp [φ]
    have last : φ (X none) = v none := by simp [φ]
    rw [const,time,last,← inc i]
    dsimp [q]
    rw [← mul_prod_erase univ (fun j => (u j)^2) (mem_univ i)]
    ring
  change φ (eval₂Hom C (Sum.elim U Y) P) = _
  rw [map_eval₂Hom]
  have cf : φ.comp C = eval p := by ext i <;> simp [φ]
  have axes : (fun j => φ (Sum.elim U Y j)) = Sum.elim u (fun j => q*b j) := by
    funext j; cases j with | inl i => exact uu i | inr i => exact yy i
  rw [cf,axes,coe_eval₂Hom,eval₂_eq_eval_map]
  simpa using scaleGridSection (map (eval p) P) A B degree u b 1 q

/-- A compact coefficient parameter set gives one coefficient-mass bound
on any fixed polyradius for all specializations of a polynomial family.
The corresponding Taylor sum equals its actual polynomial value. -/
theorem polynomialTaylorFamily {π σ : Type*} [Fintype σ] (P : MvPolynomial σ (MvPolynomial π ℂ))
    (S : Set (π → ℂ)) (compact : IsCompact S) (R : σ → ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ p ∈ S, let G : MvPowerSeries σ ℂ := (map (eval p) P : MvPolynomial σ ℂ)
      Summable (taylorMajorant G R) ∧ (∑' m, taylorMajorant G R m) ≤ H ∧
      ∀ z : σ → ℂ, (∑' m, taylorTerm G z m) = eval z (map (eval p) P) := by
  let mass (p : π → ℂ) := ∑ m ∈ P.support, ‖eval p (P.coeff m)‖*∏ i, R i^(m i)
  have cont : Continuous mass := by
    apply continuous_finsetSum
    intro m _
    exact (P.coeff m).continuous_eval.norm.mul continuous_const
  obtain ⟨K,bnd⟩ := compact.bddAbove_image cont.continuousOn
  refine ⟨max 0 K,le_max_left ..,?_⟩
  intro p hp G
  have entry (m) : G.coeff m = eval p (P.coeff m) := by simp [G,coeff_map]
  have outside (m) (hm : m ∉ P.support) : G.coeff m = 0 := by
    rw [entry,notMem_support_iff.mp hm,map_zero]
  have maj (m) (hm : m ∉ P.support) : taylorMajorant G R m = 0 := by simp [taylorMajorant,outside m hm]
  have finite : (Function.support (taylorMajorant G R)).Finite :=
    P.support.finite_toSet.subset (fun m h => by_contra fun hm => h (maj m hm))
  refine ⟨summable_of_hasFiniteSupport finite,?_,?_⟩
  · rw [tsum_eq_sum maj]
    apply le_trans _ (le_max_right 0 K)
    apply le_trans _ (bnd ⟨p,hp,rfl⟩)
    simp [mass,taylorMajorant,entry]
  · intro z
    rw [tsum_eq_sum (s := P.support) (fun m hm => by simp [taylorTerm,outside m hm]),← eval₂_eq_eval_map,eval₂_eq']
    simp only [taylorTerm,entry]


/-- Positive lower bound for the common row denominator, independent of
the choice of sample, every section coefficient and the mesh size. -/
theorem pairedGridDenominator {r : ℕ} {A B : Matrix (Fin 5) (Fin 5) ℂ} {θ : Fin 5 → ℂ} {C₀ : ℝ}
    (hC : 1 ≤ C₀) (point : PairedDirectionPoint A B θ C₀) (idx : Fin (r+1) ↪ Fin 5) :
    let u := directionRatios A (integralDirection point.left) ∘ idx
    (1/2:ℝ)*(1/C₀^2)^(2*(r+1)) ≤ ‖(1-θ 0*(point.z:ℂ))*∏ j, (u j)^2‖ := by
  intro u
  have le := prod_le_prod₀ (s := (univ : Finset (Fin (r+1)))) (f := fun _ => (1/C₀^2)^2)
      (g := fun i => ‖u i‖^2) (fun _ _ => sq_nonneg _) (fun i _ => pow_le_pow_left₀ (by positivity)
        (balancedRatioBounds hC point.leftBalance (idx i)).1 2)
  simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul] at le
  simpa [norm_mul,norm_prod,norm_pow] using
      mul_le_mul point.rootDenominator le (by positivity) (norm_nonneg _)

/-- On an actual balanced incidence point, the normalized columns on a
paired projection have the preceding polynomial representation. The
common denominator has a uniform positive lower bound on the entire box. -/
theorem pairedGridTaylorRow {r : ℕ} {π : Type*} {A B : Matrix (Fin 5) (Fin 5) ℂ}
    {θ : Fin 5 → ℂ} {C₀ : ℝ} (hC : 1 ≤ C₀) (point : PairedDirectionPoint A B θ C₀)
    (idx : Fin (r+1) ↪ Fin 5) (axis : idx 0 = 0)
    (center : Fin r → MvPolynomial π ℂ) (s : MvPolynomial π ℂ)
    (P : MvPolynomial (Fin (r+1) ⊕ Fin (r+1)) (MvPolynomial π ℂ))
    (p : π → ℂ) (v₀ : ℂ) (time : eval p s*v₀ = point.z) (l b : ℕ)
    (degree : ∀ m ∈ (map (eval p) P).support, (∑ i, m (.inl i)) = l ∧ (∑ i, m (.inr i)) = b) :
    let u := directionRatios A (integralDirection point.left) ∘ idx
    let y := directionRatios B (integralDirection point.right) ∘ idx
    let v := Option.elim' v₀ (fun i => u i.succ-eval p (center i))
    let den := (1-θ 0*(point.z:ℂ))*∏ j, (u j)^2
    (1/2:ℝ)*(1/C₀^2)^(2*(r+1)) ≤ ‖den‖ ∧
      eval v (map (eval p) (pairedTaylorPolynomial (θ ∘ idx) center s P)) =
        den^b*eval (Sum.elim u y) (map (eval p) P) := by
  intro u y v den
  have inv : 0 < 1/C₀ := by positivity
  have nz : 1-θ 0*(point.z:ℂ) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le point.rootDenominator)
  have ua : A.mulVec (integralDirection point.left) 0 ≠ 0 :=
    norm_pos_iff.mp (inv.trans_le (point.leftBalance.conjugate 0).1)
  have ub : B.mulVec (integralDirection point.right) 0 ≠ 0 :=
    norm_pos_iff.mp (inv.trans_le (point.rightBalance.conjugate 0).1)
  obtain ⟨scale,hs⟩ := point.incidence
  constructor
  · exact pairedGridDenominator hC point idx
  · have unit : u 0 = 1 := by simp [u,axis,directionRatios,ua]
    have eqn (i) : (1-(θ ∘ idx) 0*(eval p s*v none))*(u i)^2*y i = 1-(θ ∘ idx) i*(eval p s*v none) := by
      have e := (eq_div_iff nz).mp (directionIncidenceRatios ua ub nz hs (idx i))
      change (1-θ (idx 0)*(eval p s*v₀))*(u i)^2*y i = 1-θ (idx i)*(eval p s*v₀)
      rw [time,axis]
      simpa [u,y,directionRatios,mul_comm,mul_left_comm,mul_assoc] using e
    have rep := pairedTaylorEvaluation (θ ∘ idx) center s P p v u y l b degree unit
      (fun i => by simp [v]) eqn
    simpa only [Function.comp_apply,axis,show v none = v₀ from rfl,time,den] using rep

end
end SquareFreeQuintic
