/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulTruncation
import Mathlib.Tactic

/-! The two remaining rows on the quotient by the first incidence equation. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule
noncomputable section

variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

/-- The two Koszul maps, with the order of the rows fixed as g then f. -/
def fibreBoundaryPairDifferentials (g f : R) :
    (M × M →ₗ[R] M) × (M →ₗ[R] M × M) :=
  (g • LinearMap.fst R M M + f • LinearMap.snd R M M,
    ((-f) • (LinearMap.id : M →ₗ[R] M)).prod (g • LinearMap.id))

/-- The three homology lengths for the two-element complex. -/
def fibreBoundaryPairHomology (g f : R) : Fin 3 → ℕ∞ :=
  let d := (fibreBoundaryPairDifferentials M g f).1
  let b := (fibreBoundaryPairDifferentials M g f).2
  ![Module.length R (M ⧸ d.range), Module.length R (d.ker ⧸ b.range.comap d.ker.subtype), Module.length R b.ker]

variable {M} {N : Type} [AddCommGroup N] [Module R N]

/-- Projection of a degree-one cycle to its second coordinate gives the
kernel of f on M/gM; the kernel of this projection on homology is
(0 : g)/f(0 : g). All three length identities use the same quotient map. -/
theorem fibreBoundaryPairHomologyLengths (g f : R) (q : M →ₗ[R] N) (sur : Function.Surjective q)
    (ker : q.ker=(Algebra.lsmul R R M g).range) :
    let Y := (Algebra.lsmul R R M g).ker
    let u := Algebra.lsmul R R Y f
    let v := Algebra.lsmul R R N f
    let H := fibreBoundaryPairHomology M g f
    H 0=Module.length R (N ⧸ v.range) ∧ H 1=Module.length R (Y ⧸ u.range)+Module.length R v.ker ∧
      H 2=Module.length R u.ker := by
  intro Y u v H
  let d := (fibreBoundaryPairDifferentials M g f).1
  let b := (fibreBoundaryPairDifferentials M g f).2
  have qg (a : M) : q (g • a)=0 := by
    apply LinearMap.mem_ker.mp
    rw [ker]; exact ⟨a,rfl⟩
  have kerQ {a : M} (ha : q a=0) : ∃ t : M,g • t=a := by
    have mem : a∈q.ker := ha
    rw [ker] at mem; exact mem
  let q₀ : M →ₗ[R] N ⧸ v.range := v.range.mkQ.comp q
  have ker₀ : q₀.ker=d.range := by
    ext a
    change v.range.mkQ (q a)=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨t,rfl⟩ := sur w
      obtain ⟨s,hs⟩ := kerQ (a := a-f • t) (by rw [map_sub,map_smul]; exact sub_eq_zero.mpr hw.symm)
      exact ⟨(s,t),by change g • s+f • t=a; rw [hs,sub_add_cancel]⟩
    · rintro ⟨⟨s,t⟩,rfl⟩
      refine ⟨q t,?_⟩
      change f • q t=q (g • s+f • t)
      rw [map_add,qg,zero_add,map_smul]
  have h₀ := (q₀.quotKerEquivOfSurjective (v.range.mkQ_surjective.comp sur)).length_eq
  rw [ker₀] at h₀
  let B := b.range.comap d.ker.subtype
  let π : d.ker →ₗ[R] v.ker :=
    ((q.comp (LinearMap.snd R M M)).comp d.ker.subtype).codRestrict _ (fun a => by
      have rel : g • a.val.1+f • a.val.2=0 := a.property
      change f • q a.val.2=0
      simpa only [map_add,qg,map_smul,zero_add,map_zero] using congrArg q rel)
  have onto : Function.Surjective π := by
    rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := sur w
    obtain ⟨s,hs⟩ := kerQ (a := f • t) (by rw [map_smul]; exact hw)
    exact ⟨⟨(-s,t),by change g • (-s)+f • t=0; rw [smul_neg,hs,neg_add_cancel]⟩,rfl⟩
  have kills : B≤π.ker := by
    rintro a ⟨t,ht⟩
    apply Subtype.ext
    change q a.val.2=0
    change b t=a.val at ht
    rw [←ht]; exact qg t
  let proj := B.liftQ π kills
  have surP : Function.Surjective proj := fun a => by obtain ⟨t,rfl⟩ := onto a; exact ⟨B.mkQ t,rfl⟩
  let j : Y →ₗ[R] d.ker := ((LinearMap.inl R M M).comp Y.subtype).codRestrict _ (fun a => by
    change g • a.val+f • (0:M)=0; rw [smul_zero,add_zero]; exact a.property)
  let inc := B.mkQ.comp j
  have kerI : inc.ker=u.range := by
    ext a
    change B.mkQ (j a)=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w,hw⟩
      have e : (-f) • w=a.val := congrArg Prod.fst hw
      have zero : g • w=0 := congrArg Prod.snd hw
      refine ⟨⟨-w,by change g • (-w)=0; rw [smul_neg,zero,neg_zero]⟩,Subtype.ext ?_⟩
      change f • (-w)=a.val; simpa only [smul_neg,neg_smul] using e
    · rintro ⟨w,rfl⟩
      refine ⟨-w.val,Prod.ext ?_ ?_⟩
      · change (-f) • (-w.val)=f • w.val; simp
      · change g • (-w.val)=0; rw [smul_neg,show g • w.val=0 from w.property,neg_zero]
  have image : inc.range=proj.ker := by
    ext t
    obtain ⟨a,rfl⟩ := B.mkQ_surjective t
    constructor
    · rintro ⟨y,eqn⟩
      rw [←eqn]; apply Subtype.ext
      change q 0=0; exact map_zero _
    · intro zero
      have vanish : q a.val.2=0 := congrArg Subtype.val zero
      obtain ⟨w,hw⟩ := kerQ vanish
      let y := a.val.1+f • w
      have gy : g • y=0 := by
        change g • (a.val.1+f • w)=0
        rw [smul_add,smul_comm g f,hw]; exact a.property
      refine ⟨⟨y,gy⟩,?_⟩
      apply (Submodule.Quotient.eq B).mpr
      refine ⟨-w,Prod.ext ?_ ?_⟩
      · change (-f) • (-w)=y-a.val.1; simp [y]
      · change g • (-w)=0-a.val.2; rw [smul_neg,hw,zero_sub]
  let embedding := (Submodule.quotEquivOfEq _ _ kerI.symm).trans inc.quotKerEquivRange
  let into := inc.range.subtype.comp embedding.toLinearMap
  have short : Function.Exact into proj := LinearMap.exact_iff.mpr (by
    change proj.ker=(inc.range.subtype.comp embedding.toLinearMap).range
    exact image.symm.trans ((LinearMap.range_comp_of_range_eq_top inc.range.subtype embedding.range).trans (Submodule.range_subtype _)).symm)
  have h₁ := Module.length_eq_add_of_exact into proj (inc.range.subtype_injective.comp embedding.injective) surP short
  let k : b.ker →ₗ[R] u.ker := (b.ker.subtype.codRestrict Y (fun a =>
    show g • a.val=0 from congrArg Prod.snd a.property)).codRestrict u.ker (fun a => by
      apply Subtype.ext
      change f • a.val=0
      have eqn : (-f) • a.val=0 := congrArg Prod.fst a.property
      simpa only [neg_smul,neg_eq_zero] using eqn)
  have bij : Function.Bijective k := by
    refine ⟨fun a b h => Subtype.ext (congrArg (fun w : u.ker => w.val.val) h),?_⟩
    rintro ⟨⟨a,ha⟩,hf⟩
    refine ⟨⟨a,Prod.ext ?_ ha⟩,rfl⟩
    change (-f) • a=0
    rw [neg_smul,show f • a=0 from congrArg Subtype.val hf,neg_zero]
  exact ⟨h₀,h₁,(LinearEquiv.ofBijective k bij).length_eq⟩

end
end SquareFreeQuintic
