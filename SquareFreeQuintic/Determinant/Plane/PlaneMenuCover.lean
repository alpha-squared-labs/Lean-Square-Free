/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-! Finite choice of independent column families on a polynomial parameter space. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Matrix
noncomputable section

private theorem finiteNonvanishing {R I : Type*} [CommRing R] [IsNoetherianRing R]
    (f : I → R) : ∃ S : Finset I, ∀ J : Ideal R,
      (∃ i,f i ∉ J) → ∃ i ∈ S,f i ∉ J := by
  classical
  obtain ⟨G,sub,gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range f)).mp
    (IsNoetherian.noetherian _)
  choose lift hl using fun x : G => sub x.property
  refine ⟨G.attach.image lift,fun J ⟨i,hi⟩ => ?_⟩
  by_contra! bad
  apply hi
  have inside : Submodule.span R (Set.range f) ≤ J := by
    rw [gen,Submodule.span_le]
    intro x hx
    change x ∈ J
    rw [← show f (lift ⟨x,hx⟩)=x from hl ⟨x,hx⟩]
    exact bad _ (mem_image_of_mem lift (mem_attach _ _))
  exact inside (Submodule.subset_span (Set.mem_range_self i))

/-- On a finite-dimensional coefficient space a finite subcollection of the
candidate polynomial families suffices wherever any candidate is independent.
The candidates may have different cardinalities and unbounded degrees. -/
theorem polynomialColumnFiniteCover {σ τ I : Type*} [Finite σ] (count : I → ℕ)
    (P : (i : I) → Fin (count i) → MvPolynomial τ (MvPolynomial σ ℂ)) :
    ∃ S : Finset I, ∀ x : σ → ℂ,
      (∃ i, LinearIndependent ℂ (fun j => map (eval x) (P i j))) →
      ∃ i ∈ S, LinearIndependent ℂ (fun j => map (eval x) (P i j)) := by
  classical
  let supp (i) := univ.biUnion (fun j => (P i j).support)
  let A (i) : Matrix (Fin (count i)) (supp i) (MvPolynomial σ ℂ) := fun j m => (P i j).coeff m.val
  let W := (i : I) × (Fin (count i) ↪ supp i)
  let minor (s : W) := ((A s.1).submatrix id s.2).det
  have criterion (i) (x : σ → ℂ) :
      LinearIndependent ℂ (fun j => map (eval x) (P i j)) ↔
      ∃ e : Fin (count i) ↪ supp i, eval x (minor ⟨i,e⟩)≠0 := by
    let M := (A i).map (eval x)
    have equiv : LinearIndependent ℂ (fun j => map (eval x) (P i j)) ↔ LinearIndependent ℂ M.row := by
      let restrict : MvPolynomial τ ℂ →ₗ[ℂ] (supp i → ℂ) :=
        LinearMap.pi (fun m => lcoeff ℂ m.val)
      have entry (j) : restrict (map (eval x) (P i j))=M.row j := by
        funext m
        change (map (eval x) (P i j)).coeff m.val = (eval x) ((P i j).coeff m.val)
        exact coeff_map (eval x) (P i j) m.val
      constructor
      · intro ind
        apply Fintype.linearIndependent_iff.mpr
        intro c z j
        apply Fintype.linearIndependent_iff.mp ind c _ j
        ext m
        by_cases hm : m∈supp i
        · have eqn := congrFun z ⟨m,hm⟩
          have row (j) : M j ⟨m,hm⟩ = (eval x) ((P i j).coeff m) := rfl
          simpa [row,coeff_map] using eqn
        · have outside (j) : (P i j).coeff m=0 := by
            apply notMem_support_iff.mp
            exact fun hj => hm (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
          simp [coeff_map,outside]
      · intro ind
        exact LinearIndependent.of_comp restrict (by simpa only [Function.comp_def,entry] using ind)
    rw [equiv, Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    simp only [minor,RingHom.map_det]
    rfl
  obtain ⟨S,cover⟩ := finiteNonvanishing minor
  refine ⟨S.image Sigma.fst,fun x ⟨i,hi⟩ => ?_⟩
  obtain ⟨e,he⟩ := (criterion i x).mp hi
  obtain ⟨w,hw,h⟩ := cover (RingHom.ker (eval x)) ⟨⟨i,e⟩,he⟩
  exact ⟨w.1,mem_image_of_mem _ hw,(criterion w.1 x).mpr ⟨w.2,h⟩⟩

/-- Independent columns after substitution by bounded plane forms can be
selected from finitely many candidate lists, uniformly in all their coefficients. -/
theorem boundedPlaneColumnFiniteCover {J I : Type*} [Finite J] (bound : ℕ) (count : I → ℕ)
    (Q : (i : I) → Fin (count i) → MvPolynomial J ℂ) :
    ∃ S : Finset I, ∀ f : J → restrictTotalDegree (Fin 3) ℂ bound,
      (∃ i, LinearIndependent ℂ (fun j => aeval (fun k => (f k).val) (Q i j))) →
      ∃ i ∈ S, LinearIndependent ℂ (fun j => aeval (fun k => (f k).val) (Q i j)) := by
  classical
  let σ := J × {s : Fin 3 →₀ ℕ // s.degree ≤ bound}
  let R := MvPolynomial σ ℂ
  let U := (boundedCoefficientEquiv (Fin 3) R J bound).symm (fun t : σ => X t)
  let P (i) (j : Fin (count i)) := aeval (fun k => (U k).val) (map (C : ℂ →+* R) (Q i j))
  obtain ⟨S,cover⟩ := polynomialColumnFiniteCover count P
  refine ⟨S,fun f ind => ?_⟩
  let x : σ → ℂ := boundedCoefficientEquiv (Fin 3) ℂ J bound f
  have spec (k) : map (eval x) (U k).val = (f k).val := by
    ext m
    rw [coeff_map]
    by_cases h : m.degree≤bound
    · let s : {m : Fin 3 →₀ ℕ // m.degree≤bound} := ⟨m,h⟩
      change eval x ((U k).val.coeff s.val)=(f k).val.coeff s.val
      simp [U,x]
    · rw [coeff_eq_zero_of_mem_restrictTotalDegree (U k).property (not_le.mp h),
          coeff_eq_zero_of_mem_restrictTotalDegree (f k).property (not_le.mp h),map_zero]
  have column (i) (j : Fin (count i)) : map (eval x) (P i j)=aeval (fun k => (f k).val) (Q i j) := by
    rw [show P i j=_ from rfl,map_aeval_eq_aeval_map_map]
    simp only [spec,MvPolynomial.map_map]
    have iden : (eval x).comp C=RingHom.id ℂ := by ext; simp
    rw [iden,MvPolynomial.map_id]
  simpa only [column] using cover x (by simpa only [column] using ind)

end
end SquareFreeQuintic
