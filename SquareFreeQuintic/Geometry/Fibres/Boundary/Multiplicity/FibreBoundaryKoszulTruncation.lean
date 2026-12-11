/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulPowers
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryParameterIndex
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryParameterIndex
import Mathlib.Tactic

/-! Lengths of filtered terms in the Koszul complex at a boundary point. -/

@[expose] public section
namespace SquareFreeQuintic
open Submodule LinearMap
noncomputable section
variable {R A B C : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

private theorem submoduleLengthSum {V : Type} [AddCommGroup V] [Module R V] (N : Submodule R V) :
    Module.length R V = Module.length R N + Module.length R (V ⧸ N) :=
  Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)

set_option backward.isDefEq.respectTransparency.types false in
/-- The length of a filtered term splits into the lengths of the two adjacent
images modulo the filtration and the original homology. Strictness at the
outgoing image and absorption of the deep cycles are the two hypotheses. -/
theorem fibreBoundaryFilteredHomologyLength (f : A →ₗ[R] B) (g : B →ₗ[R] C) (complex : f.range ≤ g.ker)
    (U : Submodule R B) (V : Submodule R C) (preserve : U≤V.comap g)
    (strict : V⊓g.range ≤ U.map g) (deep : U⊓g.ker ≤ f.range) :
    Module.length R (B ⧸ U) =
      Module.length R (g.ker ⧸ f.range.comap g.ker.subtype) +
      Module.length R (f.range.map U.mkQ) + Module.length R (g.range.map V.mkQ) := by
  let q := U.mapQ V g preserve
  let L := f.range.map U.mkQ
  have incl : L≤q.ker := by
    rintro _ ⟨a,ha,rfl⟩
    change V.mkQ (g a)=0
    rw [show g a=0 from complex ha,map_zero]
  let T := L.comap q.ker.subtype
  let j : g.ker →ₗ[R] q.ker := (U.mkQ.comp g.ker.subtype).codRestrict _ (fun a => by
    change V.mkQ (g a)=0; rw [show g a=0 from a.property,map_zero])
  have sur : Function.Surjective j := by
    rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := U.mkQ_surjective y
    obtain ⟨u,hu,eqn⟩ := strict (show g b∈V⊓g.range from ⟨(Submodule.Quotient.mk_eq_zero V).mp hy,⟨b,rfl⟩⟩)
    refine ⟨⟨b-u,by change g (b-u)=0; rw [map_sub,eqn,sub_self]⟩,Subtype.ext ?_⟩
    change U.mkQ (b-u)=U.mkQ b
    rw [map_sub,show U.mkQ u=0 from (Submodule.Quotient.mk_eq_zero U).mpr hu,sub_zero]
  let s := T.mkQ.comp j
  have ker : s.ker=f.range.comap g.ker.subtype := by
    ext a
    change Submodule.Quotient.mk (p := T) (j a)=0 ↔ a.val∈f.range
    rw [Submodule.Quotient.mk_eq_zero]
    change U.mkQ a.val∈L ↔ _
    constructor
    · rintro ⟨b,hb,eqn⟩
      have mem : b-a.val∈U := (Submodule.Quotient.eq U).mp eqn
      have cycle : b-a.val∈g.ker := g.ker.sub_mem (complex hb) a.property
      simpa using f.range.sub_mem hb (deep ⟨mem,cycle⟩)
    · intro ha; exact ⟨a.val,ha,rfl⟩
  have quotient := (s.quotKerEquivOfSurjective (T.mkQ_surjective.comp sur)).length_eq
  rw [ker] at quotient
  have mid := submoduleLengthSum T
  have lengthT : Module.length R T=Module.length R L := (Submodule.comapSubtypeEquivOfLe incl).length_eq
  rw [lengthT,←quotient,add_comm] at mid
  have image : q.range=g.range.map V.mkQ := by
    change (U.mapQ V g preserve).range=_
    rw [Submodule.range_mapQ]
  rw [lengthRangeSplit q,mid,image]

end
end SquareFreeQuintic
