/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.DoubleCover.PlaneCoverWindowContact
public import SquareFreeQuintic.Determinant.Plane.PlaneProjectedGrid
public import SquareFreeQuintic.Geometry.Surfaces.Plane.DoubleCover.PlaneDoubleCoverProjection
public import SquareFreeQuintic.Geometry.Branches.BranchReindex
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlanePencilReindex
import SquareFreeQuintic.Geometry.Surfaces.Plane.Projections.PlaneCoordinateChart

/-! The bounded plane chart and its full-coordinate analytic matrix. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Filter Matrix MvPolynomial
noncomputable section
universe u

/-- Select a uniformly bounded coordinate chart before using its
actual projected bidegree in the window comparison. -/
theorem planeDoubleCoverSectionChart {F : Type} [Field F] [Algebra ℂ F]
    (D : Branch F) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (left : d 0 = 2) (plane : projectedDegree D.a 2 1) :
    ∃ l : ℕ, 0 < l ∧ Nonempty (PlaneSectionChart D l 2) := by
  obtain ⟨B,i,rank,coordinates⟩ := planeBranchCoordinatePresentation D (planeDoubleCoverLeftSpan D full plane).1
  obtain ⟨I,A,_,identity,bounded,recover,_⟩ := planeUniformCoordinateChart B rank
  have product : A * B.submatrix I id = B := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← Matrix.mulVec_mulVec]
    exact recover x
  let f := Fintype.linearCombination ℂ (D.a ∘ i)
  have linear (j : Fin 5) : ∑ k, A j k • D.a (I k) = D.a j := by
    have row : ∑ k, A j k • B (I k) = B j := by
      funext m
      simpa [Matrix.mul_apply] using congrFun (congrFun product j) m
    have value (m : Fin 5) : f (B m) = D.a m := coordinates m
    simpa only [map_sum,map_smul,value] using congrArg f row
  obtain ⟨_,l,s,P,hl,hs,eqn⟩ := pairedSectionExists D (Or.inl rfl) full I
  have degree := (planeDoubleCoverProjection D full mixed left plane I hs eqn).1
  exact ⟨l,hl,⟨I,A,identity,bounded,linear,P,degree ▸ eqn⟩⟩

/-- Reorder the ambient axes without changing the selected polynomial
or the bound for its chart coefficients. -/
def reindexedPlaneSectionChart {F : Type*} [Field F] [Algebra ℂ F] (D : Branch F)
    (π : Equiv.Perm (Fin 5)) {l s : ℕ} (m : PlaneSectionChart D l s) :
    PlaneSectionChart (reindexedBranch D π) l s := by
  let I := m.idx.trans π.symm.toEmbedding
  let A := m.chart.submatrix π id
  refine ⟨I,A,?_,fun i => m.bounded (π i),?_,m.P,?_⟩
  · simpa [A,I,Matrix.submatrix_submatrix,Function.comp_def] using m.identity
  · intro j
    simp only [A,Matrix.submatrix_apply,id_eq,reindexedBranch,I,Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding,Equiv.apply_symm_apply,Algebra.smul_def,← mul_div_assoc,← sum_div]
    have row := m.coordinates (π j)
    simp only [Algebra.smul_def] at row
    rw [row]
  · have same := reindexedBranchProjection D π m.idx
    simpa only [sectionEquation,I,same.1,same.2.1] using m.sectionEq

/-- The small left-degree rows control the full five-pair determinant
at each complex embedding, with a constant independent of the chart. -/
theorem planeCoverFilteredGrid {ℓ : ℕ} (nonempty : 0<ℓ) (θ : Fin 5 → ℂ)
    (distinct : Function.Injective θ) (B : ℝ) (bound : 1≤B) (U : Matrix (Fin 5) (Fin 5) ℂ)
    (j₀ : Fin 5) (ne : (0:Fin 5)≠j₀) (order : Fin ℓ → ℕ) (P : Fin ℓ → BiPoly 5)
    (l b : ℕ) (degree : ∀ j,bidegree (pairedBoundarySection θ 0 j₀^(order j)*P j) l b)
    (leftDegree : ℕ) (w ξ D₀ : ℝ) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (row : planeCoverAnalyticRow leftDegree w (1-ξ) D₀) :
    let z := 1-ξ
    let c := D₀/(2*z*w^2)
    let saving := (c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2)
    ∃ E : ℝ, 0<E ∧ ∀ X : ℝ, 1≤X → ∀ (mesh : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), D.θ=θ → ∀ _m : PlaneSectionChart D leftDegree 2,
      ∀ (V : Matrix (Fin 5) (Fin 5) ℂ) (base : Fin 4 → ℝ), BalancedDirection U B base →
      ∀ pts : Fin ℓ → PairedDirectionPoint U V D.θ B,
        (∀ i,directionGridCell mesh (pts i).left=directionGridCell mesh base) →
        (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) →
        (∀ i,Sum.elim (U.mulVec (integralDirection (pts i).left)) (V.mulVec (integralDirection (pts i).right))
          ∈ zeroLocus ℂ (imageIdeal D (Function.Embedding.refl _))) →
        ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (pairedBoundarySection θ 0 j₀^(order j)*P j)).det‖ ≤
          E*X^(-(ξ*(∑ j,order j : ℕ)+saving)) := by
  intro z c saving
  have positive : 0<D₀ := by
    rcases row with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> positivity
  apply planePairedFilteredGrid.{u} nonempty θ distinct B bound U j₀ ne order P l b degree
    leftDegree 2 w ξ D₀ wp left right positive
  intro H roots W data
  apply planeCoverWindowContact (by decide : 2≤3) roots w z D₀ H wp.le (le_max_left ..) row
  rintro p ⟨q,hq,rfl⟩
  exact ⟨(data q hq).2.2.1,(data q hq).2.2.2⟩

end
end SquareFreeQuintic
