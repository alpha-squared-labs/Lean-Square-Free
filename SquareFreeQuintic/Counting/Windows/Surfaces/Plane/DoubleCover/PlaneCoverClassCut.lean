/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Plane.DoubleCover.PlaneCoverAnalyticGrid
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticConjugates
public import SquareFreeQuintic.Counting.Windows.Sections.InterpolatedWindowSection

/-! Full-coordinate good-prime cuts for the small rows of the plane double cover. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Matrix Finset Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u

/-- The analytic bound controls the normalized original matrix in each
embedding of the normal closure. Only the selected axes are reordered. -/
theorem planeCoverConjugateGridBound {K : Type} [Field K] [NumberField K] {A B ℓ : ℕ} (positive : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (σ : gridCoefficientField K →+* ℂ) (l b : Fin 5) (C₀ w ξ : ℝ)
    (cp : 0<C₀) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (leftDegree : ℕ) (D₀ : ℝ) (row : planeCoverAnalyticRow leftDegree w (1-ξ) D₀)
    (e : Fin ℓ → FilteredSectionIndex 5 A B) (menu : ∀ i,e i∈filteredSectionMenu 5 A B) :
    let z := 1-ξ
    let c := D₀/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let axes := Function.Embedding.refl (Fin 5)
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (mesh μ : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      PlaneSectionChart D leftDegree 2 →
      ∀ (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      (∀ i,X≤n i ∧ balancedIntegralInput T θ μ C₀ (n i,α i,β i)) →
      (∀ i,integralGridAxis T (α i)=l ∧ integralGridAxis T (β i)=b) →
      (∀ i,directionGridCell mesh (integralGridDirection T (α i) l)=
        directionGridCell mesh (integralGridDirection T (α ⟨0,positive⟩) l)) →
      (∀ i,Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))∈zeroLocus ℂ (imageIdeal D axes)) →
      ‖(conjugateFilteredMatrix (n := 0) T θ σ axes 0 1 e (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
        C*X^(-saving) := by
  intro z c saving ref axes
  let U := conjugateIntegralChart T σ
  let roots i := σ (gridFieldEmbeddings T i (θ:K))
  obtain ⟨M,hm,π,perm,samples⟩ := planeConjugateGridSamples.{u} positive T θ σ l b C₀ cp
  obtain ⟨C,cpos,estimate⟩ := planeCoverFilteredGrid.{u} positive roots (gridConjugateRootsInjective T θ model σ)
    M hm (integralGridMatrix U l) 1 (by decide) (fun i => (e i).1.val) (fun i => filteredSectionMonomial (e i))
    A B (fun i => filteredSectionDegree _ _ _ _ (menu i)) leftDegree w ξ D₀ wp left right row
  refine ⟨C,cpos,?_⟩
  filter_upwards [eventually_gt_atTop (2*‖roots 0‖),eventually_ge_atTop (1:ℝ)] with
    X large one mesh μ size F _ _ D root chart n α β data pivots boxes point
  let D' := reindexedBranch D π
  have permRoots : D'.θ=roots := funext fun i => (root (π i)).trans (perm i _).symm
  obtain ⟨pts,cells,times,inCone,matrix⟩ := samples X one large mesh μ F D root n α β data pivots boxes point
  let i₀ : Fin ℓ := ⟨0,positive⟩
  have result := estimate X one mesh size F D' permRoots (reindexedPlaneSectionChart D π chart)
    (integralGridMatrix U b) (pts i₀).left (pts i₀).leftBalance pts cells times inCone
  rwa [matrix e] at result

/-- At any finite bidegree satisfying the strict row budget, an
independent full-coordinate list cuts every actual good class. -/
theorem planeCoverFiniteSection {K : Type} [Field K] [NumberField K] {m ℓ : ℕ} (pos : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (C₀ H J : ℝ) (cp : 0<C₀) (hp : 0<H) (jp : 0<J)
    (a b' leftDegree : ℕ) (h w z D₀ ρ : ℝ) (wp : 0<w) (zp : 0<z) (z₁ : z≤1)
    (row : planeCoverAnalyticRow leftDegree w z D₀)
    (e : Fin ℓ → FilteredSectionIndex 5 (m*a) (m*b')) (menu : ∀ i,e i∈filteredSectionMenu 5 (m*a) (m*b')) :
    let ξ := 1-z
    let c := D₀/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    (ℓ:ℝ)*(m*a:ℕ)*h-saving < ρ*monomialWeight 2 ℓ →
    ∀ᶠ X : ℝ in atTop, ∀ η : ℝ, (a:ℝ)*(η/5)+(b':ℝ)*((5-2*η)/5)≤a*h →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
      (∀ i,D.θ i=T.σ i (θ:K)) → PlaneSectionChart D leftDegree 2 →
      LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b)
        (pairedBoundarySection D.θ 0 1^(e i).1.val*filteredSectionMonomial (e i))) →
      pairedClassSampleSection T θ D 2 a b' m η η w ρ H J C₀ X l b := by
  classical
  intro ξ c saving margin
  let δ := ρ*monomialWeight 2 ℓ - ((ℓ:ℝ)*(m*a:ℕ)*h-saving)
  have gap : 0<δ := sub_pos.mpr margin
  have zz : 1-ξ=z := by dsimp only [ξ]; ring
  choose C pc estimates using fun σ => planeCoverConjugateGridBound.{u} pos T θ model σ l b C₀ w ξ cp
    wp (sub_nonneg.mpr z₁) (sub_lt_self _ zp) leftDegree D₀ (zz.symm ▸ row) e menu
  let total := 1+∑ σ,C σ
  have totalPos : 0<total := by have := sum_nonneg (s := univ) (fun σ _ => (pc σ).le); dsimp [total]; linarith
  have sub (σ) : C σ≤total := by
    have h := single_le_sum (f := C) (fun t _ => (pc t).le) (mem_univ σ)
    dsimp [total]; linarith
  let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
  let axes := Function.Embedding.refl (Fin 5)
  let empty (i : Fin ℓ) : Fin 0 → Fin 5 := Fin.elim0
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr estimates,
    quinticWindowMinorVanishes (h := 5) (A := m*a) (B := m*b') (n := 0) (ℓ := ℓ) (d := 6)
      T θ model (by decide : 0<2) H J total δ hp jp totalPos gap] with X one analytic cut η height F _ _ D roots chart ind
  intro S prime product N base pts same regular mesh μ n₀ α₀ β₀ size _ _ _ _ n α β data pivot cells point heights s t ra rb
  let τ := RingHom.equivRatAlgHom K ℂ (T.σ 0)
  have live (a₀ : 𝓞 K) (h₀ : 0<‖τ (a₀:K)‖) : a₀≠0 := by rintro rfl; simp at h₀
  have kernel := integralWindowSectionCut T θ model ref D roots pos l b axes 0 1 (by decide) e menu empty empty pts s t α β
    (fun i => live _ (heights i τ).1) (fun i => live _ (heights i τ).2.1) ra rb
  apply kernel (by simpa only [Fintype.prod_empty,one_mul,mul_one,show D.θ ∘ axes=D.θ from rfl,
    show D.a ∘ axes=D.a from rfl,show D.b ∘ axes=D.b from rfl] using ind)
  intro pick
  refine cut S prime η η saving ρ product ?_ base (pts ∘ pick) (fun i => same (pick i)) ?_ l b axes 0 1 (by decide)
    e menu empty empty (s ∘ pick) (t ∘ pick) (α ∘ pick) (β ∘ pick) (fun i => ra (pick i)) (fun i => rb (pick i)) (fun i => heights (pick i)) ?_
  · have scaled := mul_le_mul_of_nonneg_left height
      (mul_nonneg (Nat.cast_nonneg ℓ) (Nat.cast_nonneg m) : 0≤(ℓ:ℝ)*m)
    simp only [add_zero,Nat.cast_mul,δ]
    linarith only [scaled]
  · intro p hp'
    let _ : Fact p.Prime := ⟨prime p hp'⟩
    obtain ⟨vars,a₀,b₀,G,na,nb,z₀,jac,rows⟩ := regular p hp'
    exact ⟨vars,a₀,b₀,G,na,nb,z₀,jac,fun i => rows (pick i)⟩
  · intro σ
    have est := analytic σ mesh μ size F D roots chart (n ∘ pick) (α ∘ pick) (β ∘ pick)
      (fun i => data (pick i)) (fun i => pivot (pick i))
      (fun i => (cells (pick i)).trans (cells (pick ⟨0,pos⟩)).symm) (fun i => point (pick i))
    rw [zz] at est
    exact est.trans (mul_le_mul_of_nonneg_right (sub σ) (Real.rpow_nonneg (zero_le_one.trans one) _))

end
end SquareFreeQuintic
