/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySlice
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Tactic

/-! Parameter multiplicities on a possibly nonreduced section of the incidence cone. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter LinearMap Submodule
open scoped Topology
noncomputable section

private theorem lengthRangeSplit {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Module.length R M = Module.length R f.ker + Module.length R f.range := by
  apply Module.length_eq_add_of_exact f.ker.subtype f.rangeRestrict f.ker.subtype_injective
  · rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  · intro x
    change f.rangeRestrict x = 0 ↔ ∃ y : f.ker, y.val=x
    constructor
    · intro zero; exact ⟨⟨x,congrArg Subtype.val zero⟩,rfl⟩
    · rintro ⟨y,rfl⟩; exact Subtype.ext y.property

set_option backward.isDefEq.respectTransparency.types false in
private theorem lengthIndexComp {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g f : Module.End R M) (kf : Module.length R f.ker ≠ ⊤) (kg : Module.length R g.ker ≠ ⊤)
    (cf : Module.length R (M ⧸ f.range) ≠ ⊤) (cg : Module.length R (M ⧸ g.range) ≠ ⊤) :
    let h := g ∘ₗ f
    Module.length R h.ker ≠ ⊤ ∧ Module.length R (M ⧸ h.range) ≠ ⊤ ∧
      ((Module.length R (M ⧸ h.range)).toNat : ℤ) - (Module.length R h.ker).toNat =
        ((Module.length R (M ⧸ g.range)).toNat - ((Module.length R g.ker).toNat : ℤ)) +
        ((Module.length R (M ⧸ f.range)).toNat - ((Module.length R f.ker).toNat : ℤ)) := by
  intro h
  let i : f.ker →ₗ[R] h.ker := inclusion (ker_le_ker_comp f g)
  let a : h.ker →ₗ[R] g.ker := f.restrict (by simp [h])
  let b : g.ker →ₗ[R] M ⧸ f.range := f.range.mkQ ∘ₗ g.ker.subtype
  let c : (M ⧸ f.range) →ₗ[R] M ⧸ h.range := f.range.mapQ h.range g (by change f.range ≤ Submodule.comap g (g ∘ₗ f).range; rw [←Submodule.map_le_iff_le_comap,range_comp])
  let d : (M ⧸ h.range) →ₗ[R] M ⧸ g.range := factor (range_comp_le_range f g)
  have e1 : a.ker=i.range := by simp [a,i,ker_restrict,range_inclusion,h]
  have e2 : b.ker=a.range := by simp [a,b,ker_comp,Submodule.map_comap_eq,h]
  have e3 : c.ker=b.range := by simp [b,c,range_comp,ker_mapQ,comap_map_eq,h]
  have e4 : d.ker=c.range := by simp [c,d,factor,ker_mapQ,range_mapQ]
  have inject : Function.Injective i := inclusion_injective _
  have surj : Function.Surjective d := factor_surjective _
  have I := (LinearEquiv.ofInjective i inject).length_eq
  have D := LinearEquiv.ofBijective d.range.subtype ⟨d.range.subtype_injective,by
    intro x; exact ⟨⟨x,range_eq_top.mpr surj ▸ mem_top⟩,rfl⟩⟩
  have s1 := lengthRangeSplit a
  have s2 := lengthRangeSplit b
  have s3 := lengthRangeSplit c
  have s4 := lengthRangeSplit d
  rw [e1,←I] at s1
  rw [e2] at s2
  rw [e3] at s3
  rw [e4,D.length_eq] at s4
  have fa := ne_top_of_le_ne_top kg (s2 ▸ le_self_add)
  have fb := ne_top_of_le_ne_top kg (s2 ▸ le_add_self)
  have fc := ne_top_of_le_ne_top cf (s3 ▸ le_add_self)
  refine ⟨by rw [s1]; exact WithTop.add_ne_top.mpr ⟨kf,fa⟩,by rw [s4]; exact WithTop.add_ne_top.mpr ⟨fc,cg⟩,?_⟩
  rw [s1,s2,s3,s4,ENat.toNat_add kf fa,ENat.toNat_add fa fb,ENat.toNat_add fb fc,ENat.toNat_add fc cg]
  push_cast
  ring

/-- On a Noetherian module the eventual slope of the colength of the
powers of an endomorphism is the difference of cokernel and kernel lengths.
The eventual constant is exactly the length of the stabilized power kernel. -/
theorem fibreBoundaryParameterIndex {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (f : Module.End R M) (kernel : Module.length R f.ker ≠ ⊤)
    (cokernel : Module.length R (M ⧸ f.range) ≠ ⊤) :
    let slope : ℤ := (Module.length R (M ⧸ f.range)).toNat - ((Module.length R f.ker).toNat : ℤ)
    ∃ c : ℕ, (∀ n : ℕ, Module.length R (M ⧸ (f^n).range) ≠ ⊤) ∧
      ∀ᶠ n : ℕ in atTop, ((Module.length R (M ⧸ (f^n).range)).toNat : ℤ) = n*slope+c := by
  intro slope
  have power (n : ℕ) : Module.length R (f^n).ker ≠ ⊤ ∧ Module.length R (M ⧸ (f^n).range) ≠ ⊤ ∧
      ((Module.length R (M ⧸ (f^n).range)).toNat : ℤ) - (Module.length R (f^n).ker).toNat = n*slope := by
    induction n with
    | zero =>
      have k : Module.length R (f^0).ker=0 := by
        rw [pow_zero,show (1 : Module.End R M).ker=⊥ from ker_id]
        exact Module.length_eq_zero
      have c : Module.length R (M ⧸ (f^0).range)=0 := by
        rw [pow_zero,show (1 : Module.End R M).range=⊤ from range_id]
        exact Module.length_eq_zero
      rw [k,c]
      simp
    | succ n ih =>
      have step := lengthIndexComp f (f^n) ih.1 kernel ih.2.1 cokernel
      rw [pow_succ']
      refine ⟨step.1,step.2.1,?_⟩
      rw [show f*f^n = f ∘ₗ f^n from rfl,step.2.2,ih.2.2]
      dsimp [slope]; ring
  obtain ⟨k,stable⟩ := eventually_atTop.mp f.eventually_iSup_ker_pow_eq
  refine ⟨(Module.length R (f^k).ker).toNat,fun n => (power n).2.1,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have eqn := (power n).2.2
  rw [←stable n hn,stable k le_rfl] at eqn
  omega

end
end SquareFreeQuintic
