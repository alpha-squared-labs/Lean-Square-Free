/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.PlaneAnalyticCoordinates
public import SquareFreeQuintic.Geometry
public import Mathlib.RingTheory.Nullstellensatz

/-! Specializing the linear equations of a generic plane branch to balanced points. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The five generic coordinates have a rank-three coefficient matrix
over the constants, with respect to three of the actual coordinates. -/
theorem planeBranchCoordinatePresentation (D : Branch K)
    (plane : Module.finrank ℂ (Submodule.span ℂ (Set.range D.a))=3) :
    ∃ (A : Matrix (Fin 5) (Fin 3) ℂ) (s : Fin 3 → Fin 5), A.rank=3 ∧
      ∀ i, ∑ j, A i j • D.a (s j) = D.a i := by
  classical
  obtain ⟨ι, select, inj, span, independent⟩ := exists_linearIndependent' ℂ D.a
  let := Fintype.ofInjective select inj
  have card : Fintype.card ι = 3 := by rw [← finrank_span_eq_card independent, span, plane]
  let e := (Fintype.equivFinOfCardEq card).symm
  let s := select ∘ e
  have same : Set.range (D.a ∘ s) = Set.range (D.a ∘ select) :=
    EquivLike.range_comp (D.a ∘ select) e
  have expr (i) : ∃ c : Fin 3 → ℂ, ∑ j, c j • D.a (s j) = D.a i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := D.a ∘ s)).mp
    rw [same,span]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose coeff expr using expr
  let A : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of coeff
  have ident : (A : Matrix (Fin 5) (Fin 3) ℂ).submatrix s id = 1 := by
    have li : LinearIndependent ℂ (D.a ∘ s) := independent.comp e e.injective
    ext i j
    have row : A (s i) = Pi.single i 1 := by
      apply (linearIndependent_iff_injective_fintypeLinearCombination.mp li)
      simpa [A,Fintype.linearCombination_apply,Function.comp_def] using expr (s i)
    change A (s i) j = _
    rw [row]
    by_cases h : i=j <;> simp [h,Matrix.one_apply,Ne.symm]
  have rank : (A : Matrix (Fin 5) (Fin 3) ℂ).rank=3 := by
    have ge := Matrix.rank_submatrix_le (A : Matrix (Fin 5) (Fin 3) ℂ) s id
    rw [ident,rank_one,Fintype.card_fin] at ge
    exact le_antisymm (Matrix.rank_le_card_width _) ge
  exact ⟨A,s,rank,expr⟩

/-- Linear reconstruction of the generic coordinates specializes to every
complex point of the two-scale cone in the same coordinate chart. -/
theorem planeBranchCoordinatePoint (D : Branch K) (A : Matrix (Fin 5) (Fin 3) ℂ)
    (s : Fin 3 → Fin 5) (expr : ∀ i, ∑ j, A i j • D.a (s j) = D.a i)
    (a b : Fin 5 → ℂ) (point : Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) :
    A.mulVec (a ∘ s) = a := by
  funext i
  let P : BiPoly 5 := (∑ j, C (A i j)*X (Sum.inl (s j)))-X (Sum.inl i)
  have mem : P ∈ imageIdeal D (Function.Embedding.refl _) := by
    change MvPolynomial.eval₂Hom _ _ P = 0
    simp only [P,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',Sum.elim_inl,
      RingHom.comp_apply,Function.Embedding.refl_apply]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, sub_eq_zero]
    congr 1
    rw [← map_sum]
    exact congrArg C (by simpa only [Algebra.smul_def] using expr i)
  have zero := point P mem
  simpa [P,Matrix.mulVec,dotProduct,sub_eq_zero] using zero

/-- If the five left coordinates of the generic point span dimension
three, all complex points of its two-scale image lie in one rank-three
coordinate plane. Its equations are obtained in the existing image ideal. -/
theorem planeBranchLeftImage (D : Branch K)
    (plane : Module.finrank ℂ (Submodule.span ℂ (Set.range D.a))=3) :
    ∃ A : Matrix (Fin 5) (Fin 3) ℂ, A.rank=3 ∧
      ∀ a b : Fin 5 → ℂ, Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) →
        a ∈ Set.range A.mulVec := by
  classical
  obtain ⟨A,s,rank,expr⟩ := planeBranchCoordinatePresentation D plane
  refine ⟨A,rank,?_⟩
  intro a b point
  exact ⟨a ∘ s,planeBranchCoordinatePoint D A s expr a b point⟩

/-- On the project's balanced points and its actual plane branch. The
two ratios and time determine all ten normalized coordinates; the
complex radius and bound are chosen before the moving branch. -/
theorem planeBranchAnalyticChart (θ : Fin 5 → ℂ) (M Z : ℝ) (balanced : 1≤M) :
    ∃ r B : ℝ, 0<r ∧ ∀ (D : Branch K), D.θ=θ →
      Module.finrank ℂ (Submodule.span ℂ (Set.range D.a))=3 →
      ∃ s : Fin 3 ↪ Fin 5, ∃ C : Matrix (Fin 5) (Fin 3) ℂ,
        C.submatrix s id=1 ∧ (∀ i j, ‖C i j‖ ≤ 1) ∧
        ∀ (U V : Matrix (Fin 5) (Fin 5) ℂ) (p : PairedDirectionPoint U V D.θ M),
          let a := U.mulVec (integralDirection p.left)
          let b := V.mulVec (integralDirection p.right)
          Sum.elim a b ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _)) → |p.z|≤Z →
          let t : Fin 3 → ℂ := ![a (s 1)/a (s 0),a (s 2)/a (s 0),(p.z : ℂ)]
          (∀ i, planeChartLinear C t i = a i/a (s 0)) ∧
          planeChartRatios C θ t = (directionRatios U (integralDirection p.left),
            directionRatios V (integralDirection p.right)) ∧
          ∀ q, dist q t ≤ r → AnalyticAt ℂ (planeChartRatios C θ) q ∧
            (∀ i, ‖(planeChartRatios C θ q).1 i‖ ≤ B) ∧
            (∀ i, ‖(planeChartRatios C θ q).2 i‖ ≤ B) := by
  obtain ⟨r,B,pos,charts⟩ := planeBalancedCoordinateChart θ M Z balanced
  refine ⟨r,B,pos,?_⟩
  intro D roots plane
  obtain ⟨A,rank,contains⟩ := planeBranchLeftImage D plane
  obtain ⟨s,C,ident,bound,use⟩ := charts A rank
  refine ⟨s,C,ident,bound,?_⟩
  subst θ
  intro U V p a b point z
  exact use U V p (contains a b point) z

end
end SquareFreeQuintic
