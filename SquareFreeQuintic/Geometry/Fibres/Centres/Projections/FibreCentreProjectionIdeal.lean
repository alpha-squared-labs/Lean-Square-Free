/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectionEquation
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! The kernel of projection onto three parallel intercepts and a
homogeneous equation detecting the projection centre. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₃" => MvPolynomial (Fin 3) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- A homogeneous equation of the original surface with nonzero value at
the projection centre, obtained from the disjoint line at infinity. -/
theorem fibreCentreEquationOffDirection {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (s : Fin 2 → ℂ) (c : Fin 3 → ℂ) (H : Pl) (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal x) H)
    (away : eval (fibreCentreMinors (fibreCentreInterceptDirection s) (fibreCentreSlopeFrame c)) H≠0) :
    ∃ (F : A₅) (d : ℕ), F.IsHomogeneous d ∧ aeval x F=0 ∧ eval (fibreCentreSlopeFrame c) F≠0 := by
  by_contra! vanish
  let v := fibreCentreInterceptDirection s
  let w := fibreCentreSlopeFrame c
  have frame := fibreCentreMinorIndependent v w 4 1 (by change (1:ℂ)*1-c 2*0≠0; norm_num)
  apply away ((inc v w frame).mpr ⟨0,1,Or.inr one_ne_zero,?_⟩)
  intro F mem
  simp only [zero_smul,one_smul,zero_add]
  conv_lhs => rw [←sum_homogeneousComponent F,map_sum]
  apply Finset.sum_eq_zero
  intro n _
  have hom := homogeneousComponent_isHomogeneous n F
  exact vanish _ n hom ((fibreCentreSurfaceEquation x _ hom).mp (fibreCentreSurfaceHomogeneous x F mem n))

/-- Any affine relation of the generic point holds at the normalized
coordinates of every cone point with nonzero first coordinate. -/
private theorem affineRelation {K : Type} [Field K] [Algebra ℂ K] (t : K) (u : Fin 3 → K)
    (z : Fin 5 → ℂ) (z0 : z 0≠0)
    (lies : ∀ F∈fibreCentreSurfaceIdeal (fibreCentrePointFrame t u),aeval z F=0)
    (G : A₄) (relation : aeval (Fin.cons t u) G=0) :
    eval (fun j : Fin 4 => z j.succ/z 0) G=0 := by
  obtain ⟨F,hom,chart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (0 : Fin 5) (le_refl G.totalDegree)
  have generic : aeval (fibreCentrePointFrame t u) F=0 := by
    rw [←chart,TauCeti.aeval_dehomogenize,Fin.insertNth_zero'] at relation
    exact relation
  have hz := lies F ((fibreCentreSurfaceEquation _ _ hom).mpr generic)
  rw [←chart]
  simpa only [Fin.succAbove_zero] using (show eval (fun j => z ((0 : Fin 5).succAbove j)/z 0) (TauCeti.dehomogenize 0 F)=0 by
      rw [TauCeti.eval_dehomogenize_div _ hom z z0,show eval z F=0 from hz,mul_zero])

private def projectAffine (c : Fin 3 → ℂ) : A₃ →ₐ[ℂ] A₄ :=
  aeval fun j => X j.succ-C (c j)*X 0

private theorem projectAt {K : Type} [Field K] [Algebra ℂ K] (y : Fin 4 → K) (c : Fin 3 → ℂ) (P : A₃) :
    aeval y (projectAffine c P)=aeval (fun j => y j.succ-algebraMap ℂ K (c j)*y 0) P := by
  unfold projectAffine
  rw [comp_aeval_apply]
  simp

/-- For a disjoint centre the zeros of the parallel equation lift to
affine points of the surface. Thus a squarefree specialized equation
generates the entire relation ideal of the generic projected coordinates. -/
theorem fibreCentreParallelKernel {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (s : Fin 2 → ℂ) (c : Fin 3 → ℂ) (H : Pl)
    (inc : fibreCentreLineIncidence (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)) H)
    (away : eval (fibreCentreMinors (fibreCentreInterceptDirection s) (fibreCentreSlopeFrame c)) H≠0)
    (rel : aeval (fibreCentreAffineLineParameters t u) (fibreCentreAffinePluckerMap H)=0)
    (reduced : Squarefree (fibreCentreParallelEquation c H)) :
    let b := fun j => u j-t*algebraMap ℂ K (c j)
    RingHom.ker (aeval (R := ℂ) b).toRingHom=Ideal.span {fibreCentreParallelEquation c H} := by
  intro b
  let Q := fibreCentreParallelEquation c H
  have vanish : aeval b Q=0 := by
    change aeval b (fibreCentreParallelChart c (fibreCentreAffinePluckerMap H))=0
    rw [fibreCentreParallelChartAt,rel,map_zero]
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr vanish))
  have rad := (isRadical_iff_span_singleton.mp reduced.isRadical).radical
  rw [←rad,←vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro P hP B atB
  let w := fibreCentreSlopeFrame c
  let v := fibreCentrePointFrame 0 B
  have hit := atB Q (Ideal.subset_span (Set.mem_singleton _))
  change eval B (fibreCentreParallelEquation c H)=0 at hit
  rw [fibreCentreParallelEquationAt] at hit
  obtain ⟨a,f,live,lies⟩ := (inc v w (fibreCentreMinorIndependent v w 0 1
    (by change (1:ℂ)*1-0*0≠0; norm_num))).mp hit
  have na : a≠0 := by
    rintro rfl
    apply away
    apply (inc _ _ (fibreCentreMinorIndependent _ _ 4 1 (by change (1:ℂ)*1-c 2*0≠0; norm_num))).mpr
    exact ⟨0,f,live,by simpa using lies⟩
  let z := a • v+f • w
  have first : z 0=a := by change a*1+f*0=a; ring
  let y (j : Fin 4) := z j.succ/z 0
  have relP : aeval (Fin.cons t u) (projectAffine c P)=0 := by
    rw [projectAt]
    simpa only [Fin.cons_succ,Fin.cons_zero,mul_comm] using (show aeval b P=0 from hP)
  have h := affineRelation t u z (first ▸ na) lies _ relP
  change aeval y (projectAffine c P)=0 at h
  rw [projectAt] at h
  have coord : (fun j => y j.succ-algebraMap ℂ ℂ (c j)*y 0)=B := by
    funext j
    change (a*B j+f*c j)/z 0-c j*((a*0+f*1)/z 0)=B j
    rw [first]
    field_simp
    ring
  exact coord ▸ h

end
end SquareFreeQuintic
