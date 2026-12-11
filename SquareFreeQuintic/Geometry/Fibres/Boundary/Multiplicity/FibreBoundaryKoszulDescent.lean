/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundaryKoszulPair
import Mathlib.Tactic

/-! Removing the first regular row of the three-element Koszul complex. -/

@[expose] public section
namespace SquareFreeQuintic
open LinearMap Submodule
noncomputable section
variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

/-- The three Koszul maps. Degree one is ordered by (x,g,f), degree two
by (g∧f,x∧g,x∧f), and degree three by x∧g∧f. -/
def fibreBoundaryTripleDifferentials (x g f : R) :
    ((M × M × M) →ₗ[R] M) × ((M × M × M) →ₗ[R] (M × M × M)) × (M →ₗ[R] (M × M × M)) :=
  let a := LinearMap.fst R M (M × M)
  let b := (LinearMap.fst R M M).comp (LinearMap.snd R M (M × M))
  let c := (LinearMap.snd R M M).comp (LinearMap.snd R M (M × M))
  let idM : M →ₗ[R] M := LinearMap.id
  (x • a + g • b + f • c,
    (-g • b - f • c).prod ((x • b - f • a).prod (x • c + g • a)),
    (x • idM).prod ((f • idM).prod ((-g) • idM)))

/-- The four homology lengths in the displayed coordinates. -/
def fibreBoundaryTripleHomology (x g f : R) : Fin 4 → ℕ∞ :=
  let (d₁,d₂,d₃) := fibreBoundaryTripleDifferentials M x g f
  ![Module.length R (M ⧸ d₁.range),Module.length R (d₁.ker ⧸ d₂.range.comap d₁.ker.subtype),
    Module.length R (d₂.ker ⧸ d₃.range.comap d₂.ker.subtype),Module.length R d₃.ker]

variable {M} {N : Type} [AddCommGroup N] [Module R N]

private theorem quotientLength {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (π : V →ₗ[R] W) (B : Submodule R V) (ker : π.ker=B) (sur : Function.Surjective π) :
    Module.length R (V ⧸ B)=Module.length R W := by
  rw [←ker]; exact (π.quotKerEquivOfSurjective sur).length_eq

/-- Modding out by a regular first parameter preserves the three lower
homology lengths and kills the third homology. The target module and the
surjection may be any presentation of the quotient by the first parameter. -/
theorem fibreBoundaryRegularKoszulDescent (x g f : R) (q : M →ₗ[R] N) (sur : Function.Surjective q)
    (reg : IsSMulRegular M x) (ker : q.ker=(Algebra.lsmul R R M x).range) :
    let H := fibreBoundaryTripleHomology M x g f
    let h := fibreBoundaryPairHomology N g f
    H 0=h 0 ∧ H 1=h 1 ∧ H 2=h 2 ∧ H 3=0 := by
  intro H h
  let ds := fibreBoundaryTripleDifferentials M x g f
  let d₁ := ds.1
  let d₂ := ds.2.1
  let d₃ := ds.2.2
  let d := (fibreBoundaryPairDifferentials N g f).1
  let b := (fibreBoundaryPairDifferentials N g f).2
  have qx (a : M) : q (x • a)=0 := by apply LinearMap.mem_ker.mp; rw [ker]; exact ⟨a,rfl⟩
  have lift {a : M} (ha : q a=0) : ∃ t : M,x • t=a := by have mem : a∈q.ker := ha; rwa [ker] at mem
  have vanish {a : M} (ha : x • a=0) : a=0 := reg (ha.trans (smul_zero x).symm)
  let π₀ := d.range.mkQ.comp q
  have ker₀ : π₀.ker=d₁.range := by
    ext a
    change d.range.mkQ (q a)=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨v,w⟩,eqn⟩
      obtain ⟨v,rfl⟩ := sur v
      obtain ⟨w,rfl⟩ := sur w
      obtain ⟨u,hu⟩ := lift (a := a-g • v-f • w) (by
        change g • q v+f • q w=q a at eqn
        rw [map_sub,map_sub,map_smul,map_smul,←eqn]; abel)
      exact ⟨(u,v,w),by change x • u+g • v+f • w=a; rw [hu]; abel⟩
    · rintro ⟨⟨u,v,w⟩,rfl⟩
      exact ⟨(q v,q w),by change g • q v+f • q w=q (x • u+g • v+f • w); simp only [map_add,qx,map_smul,zero_add]⟩
  have h₀ := quotientLength π₀ _ ker₀ (d.range.mkQ_surjective.comp sur)
  let r : M × M × M →ₗ[R] N × N := (q.prodMap q).comp (LinearMap.snd R M (M × M))
  let cycles := (r.comp d₁.ker.subtype).codRestrict d.ker (fun t => by
    change g • q t.val.2.1+f • q t.val.2.2=0
    have eqn : x • t.val.1+g • t.val.2.1+f • t.val.2.2=0 := t.property
    simpa only [map_add,qx,map_smul,zero_add,map_zero] using congrArg q eqn)
  let B := b.range.comap d.ker.subtype
  let π₁ := B.mkQ.comp cycles
  have sur₁ : Function.Surjective π₁ := by
    intro z
    obtain ⟨⟨⟨v,w⟩,eqn⟩,rfl⟩ := B.mkQ_surjective z
    obtain ⟨v,rfl⟩ := sur v
    obtain ⟨w,rfl⟩ := sur w
    obtain ⟨u,hu⟩ := lift (a := g • v+f • w) (by rw [map_add,map_smul,map_smul]; exact eqn)
    refine ⟨⟨(-u,v,w),?_⟩,rfl⟩
    change x • (-u)+g • v+f • w=0; rw [smul_neg,hu]; abel
  have ker₁ : π₁.ker=d₂.range.comap d₁.ker.subtype := by
    ext t
    change B.mkQ (cycles t)=0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨w,rfl⟩ := sur w
      have h₁ : (-f) • q w=q t.val.2.1 := congrArg Prod.fst hw
      have h₂ : g • q w=q t.val.2.2 := congrArg Prod.snd hw
      obtain ⟨u,hu⟩ := lift (a := t.val.2.1+f • w) (by rw [map_add,map_smul,←h₁,neg_smul,neg_add_cancel])
      obtain ⟨v,hv⟩ := lift (a := t.val.2.2-g • w) (by rw [map_sub,map_smul,←h₂,sub_self])
      refine ⟨(w,u,v),Prod.ext (reg ?_) (Prod.ext ?_ ?_)⟩
      · change x • ((-g) • u-f • v)=x • t.val.1
        have ht : x • t.val.1+g • t.val.2.1+f • t.val.2.2=0 := t.property
        rw [smul_sub,smul_comm x (-g),smul_comm x f,hu,hv,neg_smul,smul_add,smul_sub,smul_comm f g]
        abel_nf at ht ⊢; grind only
      · change x • u-f • w=t.val.2.1; rw [hu,add_sub_cancel_right]
      · change x • v+g • w=t.val.2.2; rw [hv,sub_add_cancel]
    · rintro ⟨⟨w,u,v⟩,hw⟩
      change d₂ (w,u,v)=t.val at hw
      refine ⟨q w,Prod.ext ?_ ?_⟩
      · change (-f) • q w=q t.val.2.1; rw [←hw]; change _=q (x • u-f • w)
        rw [map_sub,qx,map_smul,zero_sub,neg_smul]
      · change g • q w=q t.val.2.2; rw [←hw]; change _=q (x • v+g • w)
        rw [map_add,qx,map_smul,zero_add]
  have h₁ := quotientLength π₁ _ ker₁ sur₁
  let π₂ := ((q.comp (LinearMap.fst R M (M × M))).comp d₂.ker.subtype).codRestrict b.ker (fun t => by
    apply Prod.ext
    · have hz : x • t.val.2.1 - f • t.val.1=0 := congrArg (fun a : M × M × M => a.2.1) t.property
      change (-f) • q t.val.1=0
      rw [neg_smul,←map_smul,←sub_eq_zero.mp hz,qx,neg_zero]
    · have hz : x • t.val.2.2+g • t.val.1=0 := congrArg (fun a : M × M × M => a.2.2) t.property
      change g • q t.val.1=0
      simpa only [map_add,qx,zero_add,map_smul,map_zero] using congrArg q hz)
  have sur₂ : Function.Surjective π₂ := by
    rintro ⟨w,hw⟩; obtain ⟨w,rfl⟩ := sur w
    have hf : (-f) • q w=0 := congrArg Prod.fst hw
    have hg : g • q w=0 := congrArg Prod.snd hw
    obtain ⟨u,hu⟩ := lift (a := f • w) (by simpa only [map_smul,neg_smul,neg_eq_zero] using hf)
    obtain ⟨v,hv⟩ := lift (a := -(g • w)) (by rw [map_neg,map_smul,hg,neg_zero])
    refine ⟨⟨(w,u,v),Prod.ext (vanish ?_) (Prod.ext ?_ ?_)⟩,rfl⟩
    · change x • ((-g) • u-f • v)=0
      rw [smul_sub,smul_comm x (-g),smul_comm x f,hu,hv,neg_smul,smul_neg,smul_comm f g]; abel
    · change x • u-f • w=0; rw [hu,sub_self]
    · change x • v+g • w=0; rw [hv,neg_add_cancel]
  have ker₂ : π₂.ker=d₃.range.comap d₂.ker.subtype := by
    ext t
    constructor
    · intro eqn
      obtain ⟨w,hw⟩ := lift (show q t.val.1=0 from congrArg Subtype.val eqn)
      refine ⟨w,Prod.ext hw (Prod.ext (reg ?_) (reg ?_))⟩
      · change x • (f • w)=x • t.val.2.1
        have hz : x • t.val.2.1-f • t.val.1=0 := congrArg (fun a : M × M × M => a.2.1) t.property
        rw [smul_comm x f,hw]; exact (sub_eq_zero.mp hz).symm
      · change x • ((-g) • w)=x • t.val.2.2
        have hz : x • t.val.2.2+g • t.val.1=0 := congrArg (fun a : M × M × M => a.2.2) t.property
        rw [smul_comm x (-g),hw,neg_smul]; exact (eq_neg_of_add_eq_zero_left hz).symm
    · rintro ⟨w,hw⟩; change d₃ w=t.val at hw; apply Subtype.ext; change q t.val.1=0; rw [←hw]; exact qx w
  have h₂ := quotientLength π₂ _ ker₂ sur₂
  have top : d₃.ker=⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    exact fun a b eqn => reg (congrArg Prod.fst eqn)
  refine ⟨h₀,h₁,h₂,?_⟩
  change Module.length R d₃.ker=0
  rw [top]; exact Module.length_eq_zero

end
end SquareFreeQuintic
