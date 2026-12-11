/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicInnerChart
import all SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreConeCharts
import all SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreLinePencil
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! A dense open of nonvertex centres on a nondegenerate integral cubic surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem failsAddition {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (ind : LinearIndependent ℂ x) (dim : affineDimension (fibreCentreSurfaceIdeal x)=3) :
    let S := zeroLocus ℂ (fibreCentreSurfaceIdeal x)
    ∃ w∈S,∃ z∈S,z+w∉S := by
  classical
  let I := fibreCentreSurfaceIdeal x
  intro S
  by_contra! add
  let L : Submodule ℂ (Fin 5 → ℂ) :=
    { carrier := S
      add_mem' := fun {u v} hu hv => add v hv u hu
      zero_mem' := originOnCone I (fibreCentreSurfaceHomogeneous x)
      smul_mem' := fun c z hz => coneScale I (fibreCentreSurfaceHomogeneous x) z hz c }
  have full : L=⊤ := by
    by_contra ne
    obtain ⟨f,fn,hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr ne) inferInstance
    let e := Pi.basisFun ℂ (Fin 5)
    let c (i) := f (e i)
    let F : A₅ := ∑ i,C (c i)*X i
    have val (z : Fin 5 → ℂ) : aeval z F=f z := by
      have eqn := congrArg f (e.sum_repr z)
      simpa only [F,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self_apply,e,c,
        Pi.basisFun_repr,map_smul,smul_eq_mul,mul_comm] using eqn
    have mem : F∈I := by
      rw [←MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
      intro z hz
      rw [val]
      have im : f z∈L.map f := ⟨z,hz,rfl⟩
      simpa [hf] using im
    have hom : F.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 (fun i _ => (isHomogeneous_X ..).C_mul (c i))
    have vanish := (fibreCentreSurfaceEquation x F hom).mp mem
    have co : ∀ i,c i=0 := Fintype.linearIndependent_iff.mp ind _ (by simpa [F,Algebra.smul_def] using vanish)
    apply fn
    apply LinearMap.ext
    intro z
    rw [←val]
    simp [F,co]
  have bottom : I=⊥ := by
    apply eq_bot_iff.mpr
    intro F hF
    apply MvPolynomial.funext
    intro z
    have hz : z∈L := full ▸ Submodule.mem_top
    simpa only [aeval_eq_eval,map_zero] using hz F hF
  have rank := hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)
  change (affineDimension I : Cardinal)=_ at rank
  rw [dim,bottom,(AlgEquiv.quotientBot ℂ A₅).trdeg_eq,MvPolynomial.trdeg_of_isDomain] at rank
  norm_num at rank

/-- In the original coordinates of a nondegenerate surface there is a
nonempty open with a live zeroth pivot consisting of nonvertices. -/
theorem surfaceNonvertexOpen {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (ind : LinearIndependent ℂ x) (dim : affineDimension (fibreCentreSurfaceIdeal x)=3) :
    let I := fibreCentreSurfaceIdeal x
    let S := zeroLocus ℂ I
    ∃ G : A₅,G∉I ∧ ∀ o∈S,aeval o G≠0 → o 0≠0 ∧ ∃ w∈S,o+w∉S := by
  intro I S
  obtain ⟨w,hw,z,hz,out⟩ := failsAddition x ind dim
  change ¬∀ F∈I,aeval (z+w) F=0 at out
  push Not at out
  obtain ⟨F,mem,nz⟩ := out
  let G := aeval (R := ℂ) (fun i => X i+C (w i)) F
  have shift (v : Fin 5 → ℂ) : aeval v G=aeval (v+w) F := by
    simp only [G,comp_aeval_apply,map_add,aeval_X,aeval_C,Algebra.algebraMap_self_apply,Pi.add_def]
  have active : G∉I := fun h => nz ((shift z).symm.trans (hz G h))
  have pivot : (X 0 : A₅)∉I := by
    intro h
    have van := (fibreCentreSurfaceEquation x (X 0) (isHomogeneous_X ..)).mp h
    simp [one] at van
  refine ⟨X 0*G,fun h => ((inferInstance : I.IsPrime).mem_or_mem h).elim pivot active,?_⟩
  intro o _ val
  rw [map_mul,aeval_X,mul_ne_zero_iff,shift] at val
  exact ⟨val.1,w,hw,fun h => val.2 (h F mem)⟩

/-- On a nonempty principal open of the cubic, the pivot is live and
translation by one fixed point of the cone takes every centre off the cone. -/
theorem minimalCubicNonvertexOpen {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0=1) (ind : LinearIndependent ℂ x) (hd : projectedDegree x 2 3) :
    let I := fibreCentreSurfaceIdeal x
    let S := zeroLocus ℂ I
    ∃ G : A₅,G∉I ∧ ∀ o∈S,aeval o G≠0 → o 0≠0 ∧ ∃ w∈S,o+w∉S :=
  surfaceNonvertexOpen x one ind (fibreCentreProjectedConeDegree x one 3 (by decide) hd).1

end
end SquareFreeQuintic
