/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreFiniteCutoff
import all SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertColon
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.Ideal.Quotient.Radical
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

/-! Degree-preserving lifts of equations of an affine plane section with no points at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
noncomputable section
variable {r : ℕ}
local notation "Aff" => MvPolynomial (Fin r) ℂ
local notation "Cone" => MvPolynomial (Fin (r+1)) ℂ

private theorem finiteOrigin (U : Ideal Cone) (zero : ∀ z∈zeroLocus ℂ U,z=0) :
    Module.Finite ℂ (Cone ⧸ U) := by
  let ev := aeval (R := ℂ) (0 : Fin (r+1) → ℂ)
  let m := RingHom.ker ev.toRingHom
  have le : m≤U.radical := by
    rw [←vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro p hp z hz
    rw [zero z hz]
    exact hp
  let _ : Module.Finite ℂ (Cone ⧸ m) := Module.Finite.of_injective (Ideal.kerLiftAlg ev).toLinearMap (Ideal.kerLiftAlg_injective ev)
  let _ : Module.Finite ℂ (Cone ⧸ U.radical) := Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℂ le).toLinearMap (Ideal.Quotient.factor_surjective le)
  exact U.moduleFinite_quotient_of_radical (IsNoetherian.noetherian _)

/-- On a fixed finite-dimensional space in the image ideal, equation lifts have
a common finite degree bound, obtained by lifting just a basis. -/
private theorem lowLifts (H : Ideal Cone) (i : Fin (r+1)) (b : ℕ) :
    let φ := TauCeti.dehomogenize (R := ℂ) i
    let K := H.map φ.toRingHom
    ∃ D,∀ p∈K,p.totalDegree≤b → ∃ g∈H,g.totalDegree≤D ∧ φ g=p := by
  classical
  intro φ K
  let E : Submodule ℂ Aff := totalSpace b ⊓ K.restrictScalars ℂ
  let _ : Module.Finite ℂ (totalSpace (σ := Fin r) (K := ℂ) b) := totalSpace_finite b
  let _ : Module.Finite ℂ E := Submodule.finiteDimensional_of_le (inf_le_left : E≤totalSpace b)
  let B := Module.finBasis ℂ E
  have surj : Function.Surjective φ := fun f => ⟨_,TauCeti.dehomogenize_rename_succAbove i f⟩
  choose lift mem proj using fun j => (Ideal.mem_map_iff_of_surjective φ.toRingHom surj).mp (show (B j).val∈K from (B j).property.2)
  let D := univ.sup (fun j => (lift j).totalDegree)
  refine ⟨D,fun p hp small => ?_⟩
  let v : E := ⟨p,mem_totalSpace.mpr small,hp⟩
  let c := B.repr v
  refine ⟨∑ j,c j • lift j, Submodule.sum_mem (H.restrictScalars ℂ) (fun j _ => Submodule.smul_mem _ _ (mem j)),?_,?_⟩
  · exact totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le ..).trans (le_sup (f := fun j => (lift j).totalDegree) (mem_univ j))
  · rw [map_sum]
    simpa only [map_smul,show ∀ j,φ (lift j)=(B j).val from proj,Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (B.sum_repr v)

/-- For every sufficiently large cutoff d, every affine equation of degree
at most d lifts to a plane equation of degree at most d. Nilpotents and
irrelevant embedded components of the homogeneous section ideal are allowed. -/
theorem fibreCentreSectionPostulation (H : Ideal Cone) (hom : ∀ g∈H,∀ n,homogeneousComponent n g∈H)
    (i : Fin (r+1)) (away : ∀ z∈zeroLocus ℂ H,z i=0 → z=0) :
    let φ := TauCeti.dehomogenize (R := ℂ) i
    ∀ᶠ d : ℕ in atTop,∀ p∈H.map φ.toRingHom,p.totalDegree≤d → ∃ f∈H,f.totalDegree≤d ∧ φ f=p := by
  classical
  intro φ
  let U := Ideal.span {X i}⊔H
  let _ : Module.Finite ℂ (Cone ⧸ U) := finiteOrigin U (fun z hz => away z
    (zeroLocus_anti_mono le_sup_right hz) (by simpa only [aeval_X] using hz (X i) (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))))
  let b := Module.finrank ℂ (Cone ⧸ U)
  obtain ⟨D,low⟩ := lowLifts H i b
  have lift (d : ℕ) (p : Aff) (hp : p∈H.map φ.toRingHom) (small : p.totalDegree≤d) :
      ∃ f∈H,f.totalDegree≤ max D d ∧ φ f=p := by
    induction d generalizing p with
    | zero =>
      obtain ⟨f,hf,deg,eqn⟩ := low p hp (small.trans (Nat.zero_le _))
      exact ⟨f,hf,deg.trans (le_max_left ..),eqn⟩
    | succ d ih =>
      by_cases short : d<b
      · obtain ⟨f,hf,deg,eqn⟩ := low p hp (small.trans short)
        exact ⟨f,hf,deg.trans (le_max_left ..),eqn⟩
      have bd : b≤d := Nat.le_of_not_gt short
      let R := rename i.succAbove p
      have dR : R.totalDegree≤d+1 := (totalDegree_rename_le ..).trans small
      let π := Ideal.Quotient.mk U
      obtain ⟨L,eqn⟩ := fibreCentreFiniteCutoff U b le_rfl (π R)
      have dL : L.val.totalDegree≤d := (mem_totalSpace.mp L.property).trans bd
      have mem : R-L.val∈U := Ideal.Quotient.eq_zero_iff_mem.mp (show π (R-L.val)=0 by rw [map_sub,show π L.val=π R from eqn,sub_self])
      have drl : (R-L.val).totalDegree≤d+1 := (totalDegree_sub ..).trans (max_le dR (dL.trans (Nat.le_succ d)))
      obtain ⟨s,ds,rel⟩ := truncatedFactor H hom (isHomogeneous_X ℂ i) d drl mem
      let g := R-L.val-X i*s
      have memg : g∈H := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk H g=0 by rw [show g=R-L.val-X i*s from rfl,map_sub,rel,sub_self])
      have dg : g.totalDegree≤d+1 := (totalDegree_sub ..).trans (max_le drl
        ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega)))
      let r := φ L.val+φ s
      have dr : r.totalDegree≤d := (totalDegree_add ..).trans (max_le
        ((TauCeti.totalDegree_dehomogenize_le i _).trans dL) ((TauCeti.totalDegree_dehomogenize_le i _).trans ds))
      have decomp : φ g+r=p := by
        simp only [g,r,R,map_sub,map_mul,φ,TauCeti.dehomogenize_rename_succAbove,TauCeti.dehomogenize_X,Fin.insertNth_apply_same,one_mul]
        abel
      have hr : r∈H.map φ.toRingHom := by
        rw [←add_sub_cancel_left (φ g) r,decomp]
        exact Ideal.sub_mem _ hp (Ideal.mem_map_of_mem _ memg)
      obtain ⟨f,hf,df,eqf⟩ := ih r hr dr
      exact ⟨g+f,H.add_mem memg hf,(totalDegree_add ..).trans (max_le (dg.trans (le_max_right ..)) (df.trans (max_le_max_left D (Nat.le_succ d)))),
        (map_add φ g f).trans (eqf ▸ decomp)⟩
  filter_upwards [eventually_ge_atTop D] with d hd p hp small
  simpa only [max_eq_right hd] using lift d p hp small

end
end SquareFreeQuintic
