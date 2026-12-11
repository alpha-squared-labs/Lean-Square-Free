/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Parametrization.SurfaceParameterSaturation
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Tactic

/-! Saturation identifies the actual generators with the five base conditions in high bidegrees. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
noncomputable section
local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "w" => diagonalParameterWeights
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The two weights of a parameter monomial are the sums within its two pairs. -/
theorem diagonalParameterMonomialWeight (d : Fin 4 →₀ ℕ) :
    Finsupp.weight w d=(d 0+d 1,d 2+d 3) := by
  ext <;> simp [Finsupp.weight_eq_sum,diagonalParameterWeights,Fin.sum_univ_four]

private theorem monomialInPower (d : Fin 4 →₀ ℕ) (c : ℂ) (n : ℕ)
    (left : n≤d 0+d 1) (right : n≤d 2+d 3) : monomial d c∈diagonalIrrelevantIdeal^n := by
  let U : Ideal R₄ := Ideal.span {X 0,X 1}
  let V : Ideal R₄ := Ideal.span {X 2,X 3}
  have pair (a b : Fin 4) (le : n≤d a+d b) :
      (X a : R₄)^(d a)*X b^(d b)∈(Ideal.span {X a,X b} : Ideal R₄)^n := by
    let H : Ideal R₄ := Ideal.span {X a,X b}
    apply Ideal.pow_le_pow_right le
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (I := H) (Ideal.subset_span (Set.mem_insert _ _)) _)
      (Ideal.pow_mem_pow (I := H) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
  change monomial d c∈(U*V)^n
  rw [mul_pow,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
  exact (U^n*V^n).mul_mem_left _ (by simpa only [mul_assoc] using Ideal.mul_mem_mul (pair 0 1 left) (pair 2 3 right))

private theorem highCoefficients (f : R₄) (n : ℕ)
    (h : ∀ d∈f.support,n≤d 0+d 1 ∧ n≤d 2+d 3) : f∈diagonalIrrelevantIdeal^n := by
  rw [f.as_sum]
  exact Ideal.sum_mem _ fun d hd => monomialInPower d _ n (h d hd).1 (h d hd).2

/-- For homogeneous conditions, multiplication by a power of the irrelevant
ideal suffices to put all sufficiently large bihomogeneous pieces in I. -/
theorem diagonalHighPieceOfSaturation (I J : Ideal R₄)
    (hom : J.IsHomogeneous (weightedHomogeneousSubmodule ℂ w))
    (n : ℕ) (sat : diagonalIrrelevantIdeal^n≤I.colon (J : Set R₄)) :
    ∃ M : ℕ,∀ p q,M≤p → M≤q → ∀ f∈J,f.IsWeightedHomogeneous w (p,q) → f∈I := by
  classical
  obtain ⟨S,hs⟩ := (Ideal.IsHomogeneous.iff_exists _ J).mp hom
  let U : Set R₄ := Subtype.val '' S
  have gen : J=Submodule.span R₄ U := hs
  obtain ⟨T,sub,ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R₄) U).mp (IsNoetherian.noetherian _)
  have span : J=Ideal.span (Set.range fun t : T => t.val) := by simpa [Subtype.range_coe_subtype] using gen.trans ht
  have each (t : T) : ∃ d : ℕ × ℕ,t.val.IsWeightedHomogeneous w d := by
    obtain ⟨y,_,eqn⟩ := sub t.property
    exact eqn ▸ y.property
  choose d deg using each
  let M := univ.sup (fun t : T => max (d t).1 (d t).2)
  refine ⟨M+n,?_⟩
  intro p q hp hq f hf hdeg
  obtain ⟨v,eqn,weights⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent deg (span ▸ hf) (p,q)
  rw [hdeg.weightedHomogeneousComponent_same] at eqn
  rw [←eqn,Finsupp.sum]
  apply Ideal.sum_mem
  intro t _
  have bound : max (d t).1 (d t).2≤M := le_sup (f := fun t : T => max (d t).1 (d t).2) (mem_univ t)
  have co := highCoefficients (v t) n (by
    intro a ha
    have h := weights t a ha
    rw [diagonalParameterMonomialWeight] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add,Prod.snd_add] at h1 h2
    omega)
  have mem : t.val ∈ J := by rw [span]; exact Ideal.subset_span ⟨t,rfl⟩
  exact Submodule.mem_colon.mp (sat co) t.val mem

private theorem conditionHom (q u : Fin 5 → R₄) (hq : ∀ j,(q j).IsWeightedHomogeneous w (1,0))
    (hu : ∀ j,(u j).IsWeightedHomogeneous w (0,1)) (l s : ℕ) :
    (diagonalParameterConditions q u l s).IsHomogeneous (weightedHomogeneousSubmodule ℂ w) := by
  let G := weightedHomogeneousSubmodule ℂ w
  have powHom (I : Ideal R₄) (hom : I.IsHomogeneous G) (k : ℕ) : (I^k).IsHomogeneous G := by
    induction k with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top G
    | succ k ih => rw [pow_succ]; exact ih.mul hom
  apply Ideal.IsHomogeneous.iInf
  intro i
  apply Ideal.IsHomogeneous.mul
  · apply powHom
    apply Ideal.homogeneous_span
    rintro _ (rfl|last)
    · exact ⟨_,hq i⟩
    · obtain rfl := Set.mem_singleton_iff.mp last; exact ⟨_,hu i⟩
  · apply powHom
    apply Ideal.homogeneous_span
    rintro _ (rfl|last)
    · exact ⟨_,hq i⟩
    · obtain rfl := Set.mem_singleton_iff.mp last; exact ⟨_,(hu i).pow 2⟩

/-- In high bidegrees every polynomial satisfying all five base conditions
belongs to the product ideal of the actual coordinates on the parameter surface. -/
theorem diagonalSectionPostulation (θ A B : Fin 5 → ℂ) (distinct : Function.Injective θ)
    (det : ∀ i j,i≠j → A i*B j-A j*B i≠0) (l s : ℕ) :
    let P := diagonalParameterForms θ A B
    ∃ M : ℕ,∀ p q,M≤p → M≤q → ∀ f∈diagonalParameterConditions P.1 P.2 l s,
      f.IsWeightedHomogeneous w (p,q) → f∈diagonalSectionIdeal P.1 P.2 l s := by
  intro P
  obtain ⟨n,sat⟩ := diagonalParameterSaturation θ A B distinct det l s
  have hX := isWeightedHomogeneous_X (R := ℂ) w
  exact diagonalHighPieceOfSaturation _ _ (conditionHom _ _
    (fun i => (hX 0).sub ((hX 1).C_mul (θ i)))
    (fun i => ((hX 2).C_mul (A i)).add ((hX 3).C_mul (B i))) l s) n sat

end
end SquareFreeQuintic
