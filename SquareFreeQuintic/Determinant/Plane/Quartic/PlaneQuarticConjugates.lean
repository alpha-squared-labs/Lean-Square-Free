/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlanePencilReindex
public import SquareFreeQuintic.Determinant.Plane.PlaneProjectedGrid
public import SquareFreeQuintic.Determinant.Plane.Quartic.PlaneQuarticGrid
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Quartic.PlaneUnitWindow
public import SquareFreeQuintic.Determinant.Grid.ConjugateGridSample

/-! The full five-coordinate filtered determinant in the coefficient field
of the integral lattice. -/

@[expose] public section
namespace SquareFreeQuintic
open Matrix MvPolynomial Filter Finset OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
universe u
variable {K : Type} [Field K] [NumberField K]

/-- Restore the unnormalized conjugate coordinates of an integral
representative from its ordered projective ratios at the reference embedding. -/
private theorem restoredBlock (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ)
    (π : Equiv.Perm (Fin 5)) (perm : ∀ i x, σ (gridFieldEmbeddings T i x)=T.σ (π i) x)
    (α : 𝓞 K) (nz : (α:K)≠0) (a : Fin 5 → ℂ) (axis : a 0≠0)
    (ratios : ∀ i,a i/a 0=gridConjugateRatio T σ α i) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    ∃ c : ℂ, a=fun i => c*gridConjugateRatio T ref α (π i) := by
  intro ref
  refine ⟨a 0*T.σ 0 (α:K)/T.σ (π 0) (α:K),?_⟩
  funext i
  have eqn := ratios i
  rw [gridConjugateRatio,perm,perm] at eqn
  have live (j) : T.σ j (α:K)≠0 := (map_ne_zero_iff _ (T.σ j).injective).mpr nz
  have product := (div_eq_div_iff axis (live _)).mp eqn
  change a i=_*(T.σ (π i) (α:K)/T.σ 0 (α:K))
  field_simp [live]
  linear_combination product

/-- Conjugating an integral sample gives points on the reindexed branch
and identifies the full evaluation matrix at that embedding. -/
theorem planeConjugateGridSamples {ℓ : ℕ} (positive : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (σ : gridCoefficientField K →+* ℂ)
    (l b : Fin 5) (C₀ : ℝ) (cp : 0<C₀) :
    let U := conjugateIntegralChart T σ
    let roots := fun i => σ (gridFieldEmbeddings T i (θ:K))
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let axes := Function.Embedding.refl (Fin 5)
    ∃ M : ℝ, 1≤M ∧ ∃ π : Equiv.Perm (Fin 5),
      (∀ i x, σ (gridFieldEmbeddings T i x)=T.σ (π i) x) ∧
      ∀ X : ℝ, 1≤X → 2*‖roots 0‖<X → ∀ (mesh μ : ℕ),
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F),
      (∀ i,D.θ i=T.σ i (θ:K)) → ∀ (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      (∀ i,X≤n i ∧ balancedIntegralInput T θ μ C₀ (n i,α i,β i)) →
      (∀ i,integralGridAxis T (α i)=l ∧ integralGridAxis T (β i)=b) →
      (∀ i,directionGridCell mesh (integralGridDirection T (α i) l)=
        directionGridCell mesh (integralGridDirection T (α ⟨0,positive⟩) l)) →
      (∀ i,Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))∈zeroLocus ℂ (imageIdeal D axes)) →
      let D' := reindexedBranch D π
      let U' := integralGridMatrix U l
      let V' := integralGridMatrix U b
      ∃ pts : Fin ℓ → PairedDirectionPoint U' V' D'.θ M,
        (∀ i,directionGridCell mesh (pts i).left=directionGridCell mesh (pts ⟨0,positive⟩).left) ∧
        (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) ∧
        (∀ i,Sum.elim (U'.mulVec (integralDirection (pts i).left))
          (V'.mulVec (integralDirection (pts i).right))∈zeroLocus ℂ (imageIdeal D' axes)) ∧
        ∀ {A B : ℕ} (e : Fin ℓ → FilteredSectionIndex 5 A B),
          (Matrix.of fun i j => pairedTaylorValue (pts i) axes
            (pairedBoundarySection roots 0 1^(e j).1.val*filteredSectionMonomial (e j))) =
          conjugateFilteredMatrix (n := 0) T θ σ axes 0 1 e (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β := by
  classical
  intro U roots ref axes
  obtain ⟨π,perm⟩ := gridFieldPermutation T σ
  obtain ⟨M,hm,grid⟩ := conjugateGridSample T σ C₀ cp
  refine ⟨M,hm,π,perm,?_⟩
  intro X one large mesh μ F _ _ D root n α β data pivots boxes point D' U' V'
  have permRoots : D'.θ=roots := funext fun i => (root (π i)).trans (perm i _).symm
  choose pts time leftDir rightDir leftRat rightRat using fun i => grid θ μ (n i) (α i) (β i) l b
    (pivots i).1 (pivots i).2 (large.trans_le (data i).1) (data i).2
  let pts' : Fin ℓ → PairedDirectionPoint (integralGridMatrix U l) (integralGridMatrix U b) D'.θ M := permRoots ▸ pts
  have undo (i) : (pts' i).left=(pts i).left ∧ (pts' i).right=(pts i).right ∧ (pts' i).z=(pts i).z := by
    dsimp only [pts']
    generalize D'.θ=θ' at permRoots ⊢
    subst θ'; exact ⟨rfl,rfl,rfl⟩
  have inCone i :
      Sum.elim ((integralGridMatrix U l).mulVec (integralDirection (pts' i).left))
        ((integralGridMatrix U b).mulVec (integralDirection (pts' i).right))∈zeroLocus ℂ (imageIdeal D' axes) := by
    rw [(undo i).1,(undo i).2.1]
    have nzA : (α i:K)≠0 := by
      obtain ⟨H,J,hH,hJ,bal⟩ := (data i).2.2
      intro zero
      have lo := (bal 0).1.1
      rw [zero,map_zero,norm_zero] at lo
      exact (div_pos hH cp).not_ge lo
    have nzB : (β i:K)≠0 := by
      obtain ⟨H,J,hH,hJ,bal⟩ := (data i).2.2
      intro zero
      have lo := (bal 0).2.1
      rw [zero,map_zero,norm_zero] at lo
      exact (div_pos hJ cp).not_ge lo
    have inv : 0<1/M := by have := zero_lt_one.trans_le hm; positivity
    obtain ⟨u,hu⟩ := restoredBlock T σ π perm (α i) nzA _ (norm_pos_iff.mp (inv.trans_le ((pts i).leftBalance.conjugate 0).1))
      (fun j => congrFun (leftRat i) j)
    obtain ⟨v,hv⟩ := restoredBlock T σ π perm (β i) nzB _ (norm_pos_iff.mp (inv.trans_le ((pts i).rightBalance.conjugate 0).1))
      (fun j => congrFun (rightRat i) j)
    rw [hu,hv]
    exact reindexedBranchConePoint D π _ _ (point i) u v
  let i₀ : Fin ℓ := ⟨0,positive⟩
  refine ⟨pts',fun i => ?_,fun i => ?_,inCone,?_⟩
  · rw [(undo i).1,(undo i₀).1,leftDir,leftDir]
    exact boxes i
  · rw [(undo i).2.2,time]
    exact ⟨by positivity,one_div_le_one_div_of_le (zero_lt_one.trans_le one) (data i).1⟩
  · intro A B e
    ext i j
    simp only [Matrix.of_apply,pairedTaylorValue,conjugateFilteredMatrix,(undo i).1,(undo i).2.1,
      Fintype.prod_empty,one_mul]
    rw [show directionRatios (integralGridMatrix U l) (integralDirection (pts i).left)=_ from leftRat i,
      show directionRatios (integralGridMatrix U b) (integralDirection (pts i).right)=_ from rightRat i]
    rfl

/-- All four fixed plane rows on the original integral matrix at any complex
embedding. The same bounded pencil is relabeled for each ordering of the roots. -/
theorem planeFixedConjugateGridBound {A B ℓ : ℕ} (positive : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (σ : gridCoefficientField K →+* ℂ) (l b : Fin 5) (C₀ w ξ : ℝ)
    (cp : 0<C₀) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (leftDegree : ℕ) (exceptional : Bool) (t : ℝ)
    (source : if exceptional then leftDegree=4 ∧ t=1-ξ+3*w else planeProjectedRow leftDegree w (1-ξ) t)
    (e : Fin ℓ → FilteredSectionIndex 5 A B) (menu : ∀ i,e i∈filteredSectionMenu 5 A B) :
    let z := 1-ξ
    let c := t/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let axes := Function.Embedding.refl (Fin 5)
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (mesh μ : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ m : PlaneBranchPencilModel D, m.l=leftDegree → (exceptional=true → 2 ≤ m.v) →
      ∀ (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      (∀ i,X≤n i ∧ balancedIntegralInput T θ μ C₀ (n i,α i,β i)) →
      (∀ i,integralGridAxis T (α i)=l ∧ integralGridAxis T (β i)=b) →
      (∀ i,directionGridCell mesh (integralGridDirection T (α i) l)=
        directionGridCell mesh (integralGridDirection T (α ⟨0,positive⟩) l)) →
      (∀ i,Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))∈zeroLocus ℂ (imageIdeal D axes)) →
      ‖(conjugateFilteredMatrix (n := 0) T θ σ axes 0 1 e (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
        C*X^(-saving) := by
  classical
  intro z c saving ref axes
  let U := conjugateIntegralChart T σ
  let roots i := σ (gridFieldEmbeddings T i (θ:K))
  obtain ⟨M,hm,π,perm,grid⟩ := planeConjugateGridSamples.{u} positive T θ σ l b C₀ cp
  let B' := integralGridMatrix U l
  let columns (j) := pairedBoundarySection roots 0 1^(e j).1.val*filteredSectionMonomial (e j)
  have gridBound : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (mesh : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (Z : Branch F), Z.θ=roots → fullProjections Z 2 →
      ∀ q : PlaneBranchPencilModel Z, q.l=leftDegree → (exceptional=true → 2≤q.v) →
      ∀ (V : Matrix (Fin 5) (Fin 5) ℂ) (base : Fin 4 → ℝ), BalancedDirection B' M base →
      ∀ pts : Fin ℓ → PairedDirectionPoint B' V Z.θ M, (∀ i,directionGridCell mesh (pts i).left=directionGridCell mesh base) →
      (∀ i,0≤(pts i).z ∧ (pts i).z≤1/X) →
      (∀ i,Sum.elim (B'.mulVec (integralDirection (pts i).left)) (V.mulVec (integralDirection (pts i).right))
        ∈ zeroLocus ℂ (imageIdeal Z axes)) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) axes (columns j)).det‖≤C*X^(-saving) := by
    cases exceptional with
    | true =>
      obtain ⟨rfl,rfl⟩ := source
      obtain ⟨C,pc,est⟩ := planeUnitQuarticFilteredGrid.{u} positive roots (gridConjugateRootsInjective T θ model σ)
        M hm B' 1 (by decide) (fun i => (e i).1.val) (fun i => filteredSectionMonomial (e i))
        A B (fun i => filteredSectionDegree _ _ _ _ (menu i)) w ξ wp left right
      refine ⟨C,pc,?_⟩
      filter_upwards [est] with X atX mesh size F _ _ Z rootsEq full q deg high
      exact atX mesh size F Z rootsEq full q deg (high rfl)
    | false =>
      obtain ⟨C,pc,est⟩ := planeProjectedFilteredGrid.{u} positive roots (gridConjugateRootsInjective T θ model σ)
        M hm B' 1 (by decide) (fun i => (e i).1.val) (fun i => filteredSectionMonomial (e i))
        A B (fun i => filteredSectionDegree _ _ _ _ (menu i)) leftDegree w ξ t wp left right source
      refine ⟨C,pc,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℝ)] with X one mesh size F _ _ Z rootsEq _ q deg _
      exact est X one mesh size F Z rootsEq q deg
  obtain ⟨C,pc,est⟩ := gridBound
  refine ⟨C,pc,?_⟩
  filter_upwards [est,eventually_gt_atTop (2*‖roots 0‖),eventually_ge_atTop (1:ℝ)]
    with X bound large one mesh μ size F _ _ D root full original degree high n α β data pivots boxes point
  let D' := reindexedBranch D π
  have full' := reindexedBranchFullProjections D π full
  let m := reindexedPlanePencil D π original
  have permRoots : D'.θ=roots := funext fun i => (root (π i)).trans (perm i _).symm
  obtain ⟨pts,cells,times,inCone,matrix⟩ := grid X one large mesh μ F D root n α β data pivots boxes point
  let i₀ : Fin ℓ := ⟨0,positive⟩
  have estimate := bound mesh size F D' permRoots full' m degree high (integralGridMatrix U b) (pts i₀).left
    (pts i₀).leftBalance pts cells times inCone
  change ‖(Matrix.of fun i j => pairedTaylorValue (pts i) axes
    (pairedBoundarySection roots 0 1^(e j).1.val*filteredSectionMonomial (e j))).det‖ ≤ _ at estimate
  rwa [matrix e] at estimate

/-- The bound holds at every embedding for the original integral
representatives. Membership on the branch is required only at the
reference embedding. The scale threshold is uniform in the branch and
the grid cell. -/
theorem planeQuarticConjugateGridBound {A B ℓ : ℕ} (positive : 0<ℓ)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (σ : gridCoefficientField K →+* ℂ) (l b : Fin 5) (C₀ w ξ : ℝ)
    (cp : 0<C₀) (wp : 0<w) (left : 0≤ξ) (right : ξ<1)
    (e : Fin ℓ → FilteredSectionIndex 5 A B) (menu : ∀ i,e i∈filteredSectionMenu 5 A B) :
    let z := 1-ξ
    let c := (z+3*w)/(2*z*w^2)
    let saving := ξ*(∑ i,(e i).1.val : ℕ)+
      ((c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/(1/2+1)-(ℓ:ℝ)*(z+2*w+2))
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    let axes := Function.Embedding.refl (Fin 5)
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (mesh μ : ℕ), X^w≤(mesh:ℝ) →
      ∀ (F : Type u) [Field F] [Algebra ℂ F] (D : Branch F), (∀ i,D.θ i=T.σ i (θ:K)) →
      fullProjections D 2 → ∀ d : ℕ → ℕ, MixedDegrees D 2 d → d 0=1 → d 1=6 →
      ∀ (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      (∀ i,X≤n i ∧ balancedIntegralInput T θ μ C₀ (n i,α i,β i)) →
      (∀ i,integralGridAxis T (α i)=l ∧ integralGridAxis T (β i)=b) →
      (∀ i,directionGridCell mesh (integralGridDirection T (α i) l)=
        directionGridCell mesh (integralGridDirection T (α ⟨0,positive⟩) l)) →
      (∀ i,Sum.elim (gridConjugateRatio T ref (α i)) (gridConjugateRatio T ref (β i))∈zeroLocus ℂ (imageIdeal D axes)) →
      ‖(conjugateFilteredMatrix (n := 0) T θ σ axes 0 1 e (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
        C*X^(-saving) := by
  intro z c saving ref axes
  obtain ⟨C,pc,est⟩ := planeFixedConjugateGridBound.{u} positive T θ model σ l b C₀ w ξ cp wp left right
    4 true (1-ξ+3*w) ⟨rfl,rfl⟩ e menu
  refine ⟨C,pc,?_⟩
  filter_upwards [est] with X atX mesh μ size F _ _ Z roots full d mixed unit six
  obtain ⟨p⟩ := planeUnitBranchModel Z full mixed unit
  obtain ⟨deg,order⟩ := (planeUnitQuarticMixedCriterion Z full mixed unit p).1.mp six
  exact atX mesh μ size F Z roots full p deg (fun _ => order.ge)

end
end SquareFreeQuintic
