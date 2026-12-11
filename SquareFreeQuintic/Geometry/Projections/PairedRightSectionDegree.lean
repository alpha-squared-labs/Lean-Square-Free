/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Projections.PairedProjectionSections
import SquareFreeQuintic.Geometry.Cones.Sections.ConeRightHyperplane
import SquareFreeQuintic.Geometry.Projections.PairedImageRightSection
import SquareFreeQuintic.Geometry.Curves.Pencils.CurvePencilAtPrime
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeSectionCycle
import all SquareFreeQuintic.Geometry.Cones.Hilbert.ConeQuotientCycle
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Pencils.QuadricTimeCycle
import Mathlib.Tactic

/-! The moving left degree of a right section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem principalSectionHomogeneous {h : ℕ} {A : Ideal (BiPoly h)}
    (hom : A.IsHomogeneous (coneDegreeSpace h)) {g : BiPoly h} {d : ℤ × ℤ}
    (grade : g ∈ coneDegreeSpace h d) :
    (A ⊔ Ideal.span {g}).IsHomogeneous (coneDegreeSpace h) :=
  hom.sup (Ideal.homogeneous_span _ _ (by rintro _ ⟨rfl⟩; exact ⟨_,grade⟩))

private theorem rightHyperplaneLiftSupport (I : Fin 3 ↪ Fin 5) (z : ℂ) :
    coneProjectionRename I (genericRightHyperplane z) ∈
      Ideal.span (Set.range fun i : Fin 3 => (X (.inr (I i)) : BiPoly 5)) := by
  simp only [genericRightHyperplane,map_sum,map_mul,coneProjectionRename,rename_X,rename_C,Sum.map_inr]
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩))

set_option maxHeartbeats 1300000 in
private theorem pairedImageRightSectionOnOpen (D : Branch K) (I : Fin 3 ↪ Fin 5)
    {l s : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l s)
    (u : BiPoly 3) (live : u ∉ imageIdeal D I) {d : ℤ × ℤ} (grade : u ∈ coneDegreeSpace 3 d) :
    ∃ z : ℂ, let g := genericRightHyperplane (h := 3) z
      g ∉ imageIdeal D I ∧
      let Q := imageIdeal D I ⊔ Ideal.span {g}
      ∃ N : ℕ, ∀ n ≥ N, (coneLinearDegrees (Q.colon {u^n})).1 = l+2*s := by
  classical
  let A := imageIdeal D I
  let hp : A.IsPrime := RingHom.ker_isPrime _
  let p₀ : PrimeSpectrum (BiPoly 3) := ⟨A,hp⟩
  let T := coneMinimalComponents (A ⊔ Ideal.span {u})
  obtain ⟨bad,finite,avoids⟩ := genericRightHyperplaneAvoids (insert p₀ T)
  obtain ⟨z,hz⟩ := finite.exists_notMem
  let g := genericRightHyperplane (h := 3) z
  have gLive : g ∉ A := by
    apply avoids z hz p₀ (mem_insert_self ..)
    refine ⟨0,?_⟩
    change coneScaleEval (D.a ∘ I) (D.b ∘ I) (X (.inr 0)) ≠ 0
    simp [coneScaleEval,(D.unitCoords (I 0)).2]
  refine ⟨z,gLive,?_⟩
  let Q := A ⊔ Ideal.span {g}
  have hom : Q.IsHomogeneous (coneDegreeSpace 3) :=
    principalSectionHomogeneous (coneScaleKernelHomogeneous (D.a ∘ I) (D.b ∘ I)) (genericRightHyperplaneDegree z)
  have linear := pairedImageRightSectionLinear D I row g (genericRightHyperplaneDegree z) gLive
  obtain ⟨M,B,bound⟩ := coneLinearHilbertBound linear
  obtain ⟨N,closed⟩ := coneSectionLeftDegreeAlong hom linear u grade
  refine ⟨N,fun n hn => ?_⟩
  have zero : (coneLinearDegrees (Q ⊔ Ideal.span {u^n})).1 = 0 := by
    rw [closed n hn]
    apply sum_eq_zero
    intro p hpt
    obtain ⟨pQ,pu⟩ := mem_filter.mp hpt
    have pmin : p.asIdeal ∈ Q.minimalPrimes := by simpa [coneMinimalComponents] using pQ
    let _ : A.IsPrime := hp
    have puMin := conePrincipalSectionCommonPrime A pmin live pu
    have pT : p ∈ T := by simpa [T,coneMinimalComponents] using puMin
    have empty : ∀ j : Fin 3, X (.inr j) ∈ p.asIdeal := by
      intro j
      by_contra no
      have ng := avoids z hz p (mem_insert_of_mem pT) ⟨j,no⟩
      exact ng (pmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))
    have plin := conePrimeLinearHilbertOfBound p.asIdeal (minimalHomogeneous hom pmin) M B
      (fun n hn => (dimensionAntitone pmin.le (n,n)).trans (bound n hn))
    rw [leftDegreeZeroOnMissingBlock plin (Or.inr empty),Nat.mul_zero]
  have cut := congrArg Prod.fst (coneLinearDegreesPrincipalCut hom linear (grade.pow n))
  rw [coneLinearDegreesOfHilbert linear] at cut
  change l+2*s = (coneLinearDegrees (Q ⊔ Ideal.span {u^n})).1 +
    (coneLinearDegrees (Q.colon {u^n})).1 at cut
  rw [zero,zero_add] at cut
  exact cut.symm

set_option maxHeartbeats 1800000 in
open Classical in
/-- A general right section retained in the original branch has left
degree at least `k(l+2s)` off the right projection base. Its generic
lengths and left degrees are those of the original section. -/
theorem pairedRightSectionOffBaseDegree (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (I : Fin 3 ↪ Fin 5)
    {l s : ℕ} {P : BiPoly 3} (row : sectionEquation D I P l s) :
    let B := Ideal.span (Set.range fun i : Fin 3 => (X (.inr (I i)) : BiPoly 5))
    ∃ g : BiPoly 5, g ∈ coneDegreeSpace 5 (0,1) ∧
      coneScaleEval D.a D.b g ≠ 0 ∧ g ∈ B ∧
      let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {g}
      finrank (pairedField D I) K*(l+2*s) ≤
        ∑ p ∈ coneMinimalComponents J with ¬B ≤ p.asIdeal,
          (coneLocalQuotientLength J p).toNat*(coneLinearDegrees p.asIdeal).1 := by
  intro B
  let k := finrank (pairedField D I) K
  let lift := coneProjectionRename I
  obtain ⟨u,r,div,ug,un,compare⟩ := pairedProjectionSectionsOnOpen D full I
  obtain ⟨z,glive,N,all⟩ := pairedImageRightSectionOnOpen D I row u un ug
  let g := genericRightHyperplane (h := 3) z
  have dg : g ∈ coneDegreeSpace 3 (0,1) := genericRightHyperplaneDegree z
  have dg' := coneProjectionRenameDegree I dg
  let f := lift g
  let p := I 0
  have xp : D.a p ≠ 0 := (D.unitCoords p).1
  have yp : D.b p ≠ 0 := (D.unitCoords p).2
  have g0 : coneScaleEval D.a D.b f ≠ 0 := by
    intro zero
    apply glive
    have affine := (coneRatioEvalHomogeneousZero D.a D.b p p xp yp
      ((bidegree_iff_coneWeight f).mpr dg')).mp zero
    change coneRatioEval D.a D.b (I 0) (I 0) (coneProjectionRename I g) = 0 at affine
    rw [coneProjectionRenameEval] at affine
    exact (coneRatioEvalHomogeneousZero (D.a ∘ I) (D.b ∘ I) 0 0 xp yp
      ((bidegree_iff_coneWeight g).mpr dg)).mpr affine
  refine ⟨f,dg',g0,rightHyperplaneLiftSupport I z,?_⟩
  let Q := imageIdeal D I ⊔ Ideal.span {g}
  let J := RingHom.ker (coneScaleEval D.a D.b) ⊔ Ideal.span {f}
  have homQ : Q.IsHomogeneous (coneDegreeSpace 3) :=
    principalSectionHomogeneous (coneScaleKernelHomogeneous (D.a ∘ I) (D.b ∘ I)) dg
  have homJ : J.IsHomogeneous (coneDegreeSpace 5) :=
    principalSectionHomogeneous (coneScaleKernelHomogeneous _ _) dg'
  have qlin := pairedImageRightSectionLinear D I row g dg glive
  have jlin := branchSurfaceSectionLinearHilbert D full.1 mixed 0 1 f dg' g0
  have uw : lift u ∈ coneDegreeSpace 5 (r,r) := coneProjectionRenameDegree I ug
  obtain ⟨M,openJ⟩ := coneSectionLeftDegreeOnOpen homJ jlin (lift u) uw
  obtain ⟨L,cols⟩ := compare dg
  let t := max L (max N M)
  have tL : L≤t := le_max_left _ _
  have tN : N≤t := (le_max_left _ _).trans (le_max_right _ _)
  have tM : M≤t := (le_max_right _ _).trans (le_max_right _ _)
  have lbound := coneLinearHilbertLeftLe
    (coneLinearHilbertPrincipalColon homQ qlin (ug.pow t))
    (coneLinearHilbertPrincipalColon homJ jlin (uw.pow t)) k (k-1) (cols t tL)
  have qdegree := all t tN
  change (coneLinearDegrees (Q.colon {u^t})).1 = l+2*s at qdegree
  rw [qdegree,openJ t tM] at lbound
  apply lbound.trans
  apply sum_le_sum_of_subset_of_nonneg _ (by simp)
  intro H hH
  obtain ⟨inJ,hu⟩ := mem_filter.mp hH
  refine mem_filter.mpr ⟨inJ,fun base => hu ?_⟩
  obtain ⟨v,hv⟩ := div
  have coord : (X (.inr (I 0)) : BiPoly 5) ∈ H.asIdeal := base (Ideal.subset_span ⟨0,rfl⟩)
  have re : lift u = X (.inr (I 0))*lift v := by
    rw [hv,map_mul]
    simp [lift,coneProjectionRename]
  rw [re]
  exact H.asIdeal.mul_mem_right _ coord

end
end SquareFreeQuintic
