/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-! On a principal open, a birational coordinate projection has a reduced single-point fibre. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

private abbrev Base := MvPolynomial (Fin 2) ℂ

private theorem commonCoordinateDenominator {K : Type*} [Field K] [Algebra ℂ K] {m : ℕ}
    (a : Fin m → K) (t : Fin 2 → K)
    (gen : IntermediateField.adjoin ℂ (Set.range t) = ⊤) :
    ∃ (d : Base) (n : Fin m → Base), aeval t d ≠ 0 ∧
      ∀ j, aeval t (n j) = aeval t d * a j := by
  classical
  have frac (j : Fin m) : ∃ f g : Base, aeval t g ≠ 0 ∧ aeval t f = aeval t g * a j := by
    by_cases zero : a j = 0
    · exact ⟨0,1,by simp,by simp [zero]⟩
    have mem : a j ∈ IntermediateField.adjoin ℂ (Set.range t) := gen ▸ IntermediateField.mem_top
    obtain ⟨f,g,eq⟩ := (IntermediateField.mem_adjoin_range_iff ℂ t (a j)).mp mem
    have nz : aeval t g ≠ 0 := fun h => zero (by rw [eq,h,div_zero])
    exact ⟨f,g,nz,((eq_div_iff nz).mp eq).symm.trans (mul_comm ..)⟩
  choose f g nz value using frac
  let d := ∏ j, g j
  let n (j : Fin m) := f j * ∏ k ∈ univ.erase j, g k
  have nd : aeval t d ≠ 0 := by
    change aeval t (∏ j, g j) ≠ 0
    rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun j _ => nz j)
  refine ⟨d,n,nd,fun j => ?_⟩
  change aeval t (f j * ∏ k ∈ univ.erase j, g k) = aeval t d * a j
  rw [←show g j * ∏ k ∈ univ.erase j, g k = d from mul_prod_erase univ g (mem_univ j),
    map_mul,map_mul,value]
  ring

/-- If the retained affine coordinates are independent and generate the
generic field, the two specialization equations cut out exactly the
ideal of a single point on a fixed principal open of their plane. This
identifies the scheme fibre, including its multiplicity. -/
theorem birationalAffineFibre {K : Type*} [Field K] [Algebra ℂ K] {m : ℕ}
    (a : Fin m → K) (ι : Fin 2 → Fin m)
    (ind : AlgebraicIndependent ℂ (a ∘ ι))
    (gen : IntermediateField.adjoin ℂ (Set.range (a ∘ ι)) = ⊤) :
    ∃ d : MvPolynomial (Fin 2) ℂ, d ≠ 0 ∧ ∀ s : Fin 2 → ℂ, aeval s d ≠ 0 →
      ∃ z : Fin m → ℂ, (∀ i, z (ι i) = s i) ∧
        RingHom.ker (aeval (R := ℂ) a).toRingHom ⊔
          Ideal.span (Set.range (fun i => X (ι i) - C (s i))) =
            RingHom.ker (aeval (R := ℂ) z).toRingHom := by
  classical
  let t := a ∘ ι
  obtain ⟨d,n,nd,rep⟩ := commonCoordinateDenominator a t gen
  refine ⟨d,fun h => nd (by rw [h,map_zero]),fun s ns => ?_⟩
  let L := Localization.Away d
  let j := algebraMap Base L
  let inv : L := IsLocalization.Away.invSelf d
  let u (i : Fin m) : L := j (n i) * inv
  have isinv : j d * inv = 1 := IsLocalization.Away.mul_invSelf d
  let g : L →ₐ[ℂ] K := IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr nd)
  let h : L →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom d (isUnit_iff_ne_zero.mpr ns)
  have gj (p : Base) : g (j p) = aeval t p :=
    IsLocalization.Away.lift_eq d (g := (aeval t).toRingHom) (isUnit_iff_ne_zero.mpr nd) p
  have hj (p : Base) : h (j p) = aeval s p :=
    IsLocalization.Away.lift_eq d (g := (aeval s).toRingHom) (isUnit_iff_ne_zero.mpr ns) p
  have inj : Function.Injective g := by
    apply IsLocalization.injective_of_map_algebraMap_zero L (M := Submonoid.powers d) g.toRingHom
    intro p hp
    change g (j p)=0 at hp
    rw [gj] at hp
    rw [(algebraicIndependent_iff_injective_aeval.mp ind) (hp.trans (map_zero _).symm),map_zero]
  have gu (i : Fin m) : g (u i) = a i := by
    have e : aeval t d * g inv = 1 := by
      simpa only [map_mul,gj,map_one] using congrArg g isinv
    change g (j (n i) * inv) = a i
    rw [map_mul,gj,rep,mul_right_comm,e,one_mul]
  have chosen (i : Fin 2) : u (ι i) = j (X i) := by
    apply inj
    rw [gu,gj,aeval_X]
    rfl
  let z := h ∘ u
  have coord (i : Fin 2) : z (ι i)=s i := by
    change h (u (ι i)) = s i
    rw [chosen,hj,aeval_X]
  refine ⟨z,coord,?_⟩
  let A := MvPolynomial (Fin m) ℂ
  let U := RingHom.ker (aeval (R := ℂ) a).toRingHom
  let V : Ideal A := Ideal.span (Set.range (fun i => X (ι i) - C (s i)))
  let J := U ⊔ V
  have lift (p : A) (hp : aeval a p=0) : aeval u p=0 := by
    apply inj
    rw [comp_aeval_apply,map_zero]
    exact (funext gu).symm ▸ hp
  have sound : J ≤ RingHom.ker (aeval (R := ℂ) z).toRingHom := by
    apply sup_le
    · intro p hp
      change aeval z p=0
      rw [show aeval z p = h (aeval u p) from (comp_aeval_apply u h p).symm,lift p hp,map_zero]
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change aeval z (X (ι i) - C (s i))=0
      simp [coord]
  apply le_antisymm sound
  let q := Ideal.Quotient.mkₐ ℂ J
  let c := algebraMap ℂ (A ⧸ J)
  have ev : ∀ p : Base, q (rename ι p) = c (aeval s p) := by
    suffices q.comp (rename ι) = (Algebra.ofId ℂ (A ⧸ J)).comp (aeval s) from
      DFunLike.congr_fun this
    apply algHom_ext
    intro k
    have mem : X (ι k) - C (s k) ∈ J := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self k))
    have eq : q (X (ι k)) = q (C (s k)) := Ideal.Quotient.eq.mpr mem
    have eq' : q (C (s k)) = c (s k) := q.commutes (s k)
    simpa only [AlgHom.comp_apply,rename_X,aeval_X,Algebra.ofId_apply,c] using eq.trans eq'
  have zR (p : Base) : aeval z (rename ι p)=aeval s p := by
    rw [aeval_rename,show z ∘ ι = s from funext coord]
  have all (i : Fin m) : q (X i) = c (z i) := by
    let P := rename ι d * X i - rename ι (n i)
    have mem : P ∈ J := by
      apply Ideal.mem_sup_left
      change aeval a (rename ι d * X i - rename ι (n i)) = 0
      simp only [map_sub,map_mul,aeval_rename,aeval_X,sub_eq_zero]
      exact (rep i).symm
    have qP : q P=0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    simp only [P,map_sub,map_mul,ev,sub_eq_zero] at qP
    have zP : aeval z P=0 := sound mem
    have dz : aeval s d * z i = aeval s (n i) := by
      simpa only [P,map_sub,map_mul,aeval_X,sub_eq_zero,zR] using zP
    apply ((isUnit_iff_ne_zero.mpr ns).map c).mul_left_cancel
    rw [←map_mul,dz]
    exact qP
  have same : q = (Algebra.ofId ℂ (A ⧸ J)).comp (aeval z) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X]
    exact all i
  intro p hp
  change aeval z p=0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp (show q p=0 from ?_)
  rw [same,AlgHom.comp_apply,hp,map_zero]

end
end SquareFreeQuintic
