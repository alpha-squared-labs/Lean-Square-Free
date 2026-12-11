/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Plane.Pencils.PlaneBranchPencil
import Mathlib.Tactic

/-! The function field of the projection with q_I = 1. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℂ K]

/-- On a full surface projection, one triple with k_I s_I = 1 suffices:
its two left ratios generate the original function field, and the projection
to the complete left block is birational. -/
theorem cubicSpanTripleField (D : Branch K) (full : fullProjections D 2)
    (I : Fin 3 ↪ Fin 5) {l s : ℕ} {P : BiPoly 3} (hp : sectionEquation D I P l s)
    (unit : Module.finrank (pairedField D I) K*s=1) :
    IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => D.a (I j.succ)/D.a (I 0)))=⊤ ∧
    blockField D.a=⊤ := by
  have hs : s=1 := Nat.eq_one_of_mul_eq_one_left unit
  subst s
  rw [mul_one] at unit
  have hk := unit
  let x := D.a ∘ I
  let a (j : Fin 3) := x j/x 0
  let E := IntermediateField.adjoin ℂ (Set.range (fun j : Fin 2 => a j.succ))
  have nz i : x i≠0 := (D.unitCoords _).1
  have am (i) : a i∈E := Fin.cases (by simp [a,nz]) (fun j => IntermediateField.subset_adjoin ℂ _ ⟨j,rfl⟩) i
  have rat (i j) : x i/x j∈E := by simpa [a,div_div_div_cancel_right₀ (nz 0)] using E.div_mem (am i) (am j)
  obtain ⟨hn,hd,live,value⟩ := planeBranchRawPencil D full I hp
  let N := planeSectionWeight P (D.θ ∘ I)
  let L := planeSectionWeight P (fun _ => 1)
  have scale {F : MvPolynomial (Fin 3) ℂ} (df : F.IsHomogeneous (l+4)) :
      aeval a F=(x 0)⁻¹^(l+4)*aeval x F := by
    simpa only [Pi.smul_def,smul_eq_mul,a,div_eq_inv_mul] using df.aeval_smul_of_algebra x (x 0)⁻¹
  have nlive : aeval a L≠0 := by rw [scale hd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz 0))) live
  have nval : D.n=aeval a N/aeval a L := by
    apply (eq_div_iff nlive).mpr
    rw [scale hn,scale hd,show aeval x N=D.n*aeval x L from value]; ring
  have ev (F : MvPolynomial (Fin 3) ℂ) : aeval a F∈E :=
    (comp_aeval_apply (fun i => (⟨a i,am i⟩ : E)) E.val F) ▸ (aeval (fun i => (⟨a i,am i⟩ : E)) F).property
  have tm (i : Fin 5) : D.n-algebraMap ℂ K (D.θ i)∈E := E.sub_mem (nval ▸ E.div_mem (ev N) (ev L)) (E.algebraMap_mem _)
  have tn (i : Fin 5) : D.n-algebraMap ℂ K (D.θ i)≠0 := fun z => full.2.2.2 (sub_eq_zero.mp z ▸ isAlgebraic_algebraMap _)
  have top : E=⊤ := by
    apply top_unique
    rw [←IntermediateField.finrank_eq_one_iff_eq_top.mp hk]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
    · exact rat i j
    · let t (j : Fin 5) := D.n-algebraMap ℂ K (D.θ j)
      have rel (i : Fin 3) : t 0*x i^2*D.b (I i)=t (I i) := D.incidence _
      have eqn : D.b (I i)/D.b (I j)=t (I i)/t (I j)*(x j/x i)^2 := by
        rw [←rel i,←rel j]; field_simp [show t 0≠0 from tn 0,nz,(D.unitCoords _).2]
      exact eqn ▸ E.mul_mem (E.div_mem (tm _) (tm _)) (E.toSubalgebra.pow_mem (rat j i) 2)
  refine ⟨top,top_unique (top ▸ (show E≤blockField D.a from ?_))⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact (blockField D.a).div_mem (IntermediateField.subset_adjoin ℂ _ ⟨_,rfl⟩)
    (IntermediateField.subset_adjoin ℂ _ ⟨_,rfl⟩)

end
end SquareFreeQuintic
