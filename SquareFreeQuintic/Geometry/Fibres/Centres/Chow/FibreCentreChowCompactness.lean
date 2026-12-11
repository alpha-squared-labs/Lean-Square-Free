/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreCycleWeight
import Mathlib.Tactic

/-! Normalized limits of projective incidence forms modulo the Plücker relations. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Metric OAI.QuarticPowerFree
open scoped Topology
noncomputable section

local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

set_option backward.isDefEq.respectTransparency false in
/-- If a sequence of homogeneous forms is nonzero on decomposable minors,
one can choose representatives of their Grassmannian classes up to scalar
and a subsequence converging coefficientwise. Its limit is still nonzero
on some decomposable minors. The degree stays fixed. -/
theorem fibreCentreChowCompactness (e : ℕ) (P : ℕ → Pl) (degree : ∀ n,(P n).IsHomogeneous e)
    (minor : (Fin 5 → ℂ) → (Fin 5 → ℂ) → FibreCentrePluckerIndex → ℂ)
    (live : ∀ n,∃ v w,eval (minor v w) (P n)≠0) :
    ∃ (k : ℕ → ℕ) (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e)
      (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),StrictMono k ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ ∃ c : ℂ,c≠0 ∧ ∀ v w,eval (minor v w) (R n).val=c*eval (minor v w) (P (k n))) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧ ∃ v w,eval (minor v w) Q.val≠0 := by
  classical
  let H := homogeneousSubmodule FibreCentrePluckerIndex ℂ e
  let _ : Module.Finite ℂ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let L (v w : Fin 5 → ℂ) := (aeval (R := ℂ) (minor v w)).toLinearMap.comp H.subtype
  let N := ⨅ v,⨅ w,LinearMap.ker (L v w)
  have ker (f : H) : f∈N ↔ ∀ v w,L v w f=0 := by simp [N]
  obtain ⟨W,compl⟩ := Submodule.exists_isCompl (K := ℂ) (V := ↥H) N
  let f (n : ℕ) : H := ⟨P n,degree n⟩
  have split (n) : ∃ y : W,∀ v w,L v w y = eval (minor v w) (P n) := by
    have mem : f n∈N⊔W := by simp [compl.sup_eq_top]
    obtain ⟨a,ha,b,hb,eqn⟩ := Submodule.mem_sup.mp mem
    refine ⟨⟨b,hb⟩,fun v w => ?_⟩
    change L v w b = L v w (f n)
    rw [←eqn,map_add,(ker a).mp ha,zero_add]
  choose y repr using split
  let _ : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let E := (Module.finBasis ℂ W).equivFun
  have nonzero (n) : E (y n)≠0 := by
    intro eqn
    have zero := E.injective (eqn.trans (map_zero E).symm)
    obtain ⟨v,w,hit⟩ := live n
    exact hit (by rw [←repr,zero]; exact map_zero _)
  let c (n : ℕ) : ℂ := ((‖E (y n)‖:ℝ):ℂ)⁻¹
  have nc (n) : c n≠0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr (nonzero n)))
  let u n := c n • E (y n)
  have size (n) : ‖u n‖=1 := by
    rw [show u n=c n • E (y n) from rfl,norm_smul]
    simp [c,Complex.norm_real,(norm_ne_zero_iff.mpr (nonzero n))]
  obtain ⟨z,hz,k,incr,lim⟩ := (isCompact_sphere (0 : Fin (Module.finrank ℂ W) → ℂ) 1).tendsto_subseq
    (fun n => (mem_sphere_zero_iff_norm).mpr (size n))
  let B := H.subtype.comp (W.subtype.comp E.symm.toLinearMap)
  let R (z : Fin (Module.finrank ℂ W) → ℂ) : restrictTotalDegree FibreCentrePluckerIndex ℂ e :=
    ⟨(E.symm z).val.val,(mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp (E.symm z).val.property).totalDegree_le⟩
  refine ⟨k,fun n => R (u (k n)),R z,incr,?_,?_,(E.symm z).val.property,?_⟩
  · intro n
    refine ⟨(E.symm _).val.property,c (k n),nc _,fun v w => ?_⟩
    change L v w (E.symm (u (k n))).val=_
    simp only [u,map_smul,LinearEquiv.symm_apply_apply,SetLike.val_smul,repr,smul_eq_mul]
  · intro s
    let coeff := (MvPolynomial.lcoeff ℂ s).comp B
    exact (coeff.continuous_of_finiteDimensional.tendsto z).comp lim
  · by_contra! van
    have mem : (E.symm z).val∈N := (ker _).mpr van
    have zero : (E.symm z).val=0 := Submodule.disjoint_def.mp compl.disjoint _ mem (E.symm z).property
    have hz0 : z=0 := E.symm.injective (Subtype.ext zero |>.trans (map_zero E.symm).symm)
    simpa [hz0] using (mem_sphere_zero_iff_norm.mp hz : ‖z‖=1)

/-- From a sequence of forms with the incidence of the actual projected
surfaces, extract a sequence with the same geometric incidence and a
nontrivial Grassmannian limit. -/
theorem fibreCentreSurfaceChowSubsequence (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (x : ∀ n,Fin 5 → K n) (unit : ∀ n j,x n j≠0) (e : ℕ) (surf : ∀ n,projectedDegree (x n) 2 e)
    (P : ℕ → Pl) (degree : ∀ n,(P n).IsHomogeneous e)
    (inc : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n)) :
    ∃ (k : ℕ → ℕ) (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e)
      (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),StrictMono k ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x (k n))) (R n).val) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧ ∃ v w : Fin 5 → ℂ,
        eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0 := by
  let minor (v w : Fin 5 → ℂ) (s : FibreCentrePluckerIndex) := v s.val.1*w s.val.2-w s.val.1*v s.val.2
  obtain ⟨d,b,_,good⟩ := fibreCentreCommonProjectedPlane K x unit (fun _ => e) surf (fun _ => 1) (fun _ => one_ne_zero) 0 0 0 0
  let B := fibreCentreSliceBasis 0 0 0 0 b d
  have hit (n) : eval (minor (B 1) (B 2)) (P n)≠0 := fibreCentreInfinityChowValue _ _ (inc n) 0 0 0 0 b d
    (fibreCentreSurfaceInfinity (x n) 0 0 0 b d (good n).2)
  obtain ⟨k,R,Q,incr,forms,conv,hom,live⟩ := fibreCentreChowCompactness e P degree minor (fun n => ⟨_,_,hit n⟩)
  refine ⟨k,R,Q,incr,fun n => ⟨(forms n).1,?_⟩,conv,hom,live⟩
  obtain ⟨c,nz,repr⟩ := (forms n).2
  intro v w independent
  change eval (minor v w) (R n).val=0 ↔ _
  rw [repr,mul_eq_zero,or_iff_right nz]
  exact inc (k n) v w independent

end
end SquareFreeQuintic
