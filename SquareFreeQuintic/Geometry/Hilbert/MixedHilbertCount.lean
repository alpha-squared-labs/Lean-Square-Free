/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.NormalMonomials
import Mathlib.Data.Sym.Card

/-! Standard monomials in each bidegree, and the finite decomposition of their exponents. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial
noncomputable section

private abbrev ConeExponent (h : ℕ) := (Fin h ⊕ Fin h) →₀ ℕ

/-- One finite set of forbidden exponents works simultaneously for every
bidegree of the two-scale cone. -/
theorem coneStandardMonomials {h : ℕ} {K : Type*} [Field K] [Algebra ℂ K] (x y : Fin h → K) :
    let I := RingHom.ker (coneScaleEval x y)
    ∃ S : Finset ((Fin h ⊕ Fin h) →₀ ℕ), ∀ a b : ℕ,
      Module.finrank ℂ (coneQuotientPiece I (a,b)) =
        Nat.card {m : (Fin h ⊕ Fin h) →₀ ℕ // (∑ i, m (.inl i)) = a ∧
          (∑ i, m (.inr i)) = b ∧ ∀ e ∈ S, ¬e ≤ m} := by
  classical
  intro I
  let lo : LinearOrder (Fin h ⊕ Fin h) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  let order : MonomialOrder (Fin h ⊕ Fin h) := @MonomialOrder.degLex _ lo
    (InvImage.wf finSumFinEquiv (wellFounded_gt (α := Fin (h+h))))
  obtain ⟨S,_,normal⟩ := OAI.QuarticPowerFree.ideal_normal_finite_obstructions order I
  refine ⟨S,fun a b => ?_⟩
  let T := {m : ConeExponent h | (∑ i, m (.inl i)) = a ∧ (∑ i, m (.inr i)) = b ∧ ∀ e ∈ S, ¬e ≤ m}
  let N := restrictSupport ℂ T
  let q := Ideal.Quotient.mkₐ ℂ I
  let f := q.toLinearMap.domRestrict N
  have range : LinearMap.range f = coneQuotientPiece I (a,b) := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · apply Submodule.map_mono
      intro p hp
      exact (bidegree_iff_coneWeight p).mp fun m hm => ⟨(hp hm).1,(hp hm).2.1⟩
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨r,cong,supp,_⟩ := OAI.QuarticPowerFree.ideal_normal_form order I p
      have ev : coneScaleEval x y p = coneScaleEval x y r :=
        sub_eq_zero.mp ((map_sub ..).symm.trans (show coneScaleEval x y (p-r) = 0 from cong))
      obtain ⟨g,sub,deg,eqn⟩ := coneScaleDegreeRepresentative x y p r a b ((bidegree_iff_coneWeight p).mpr hp) ev
      refine ⟨g,fun m hm => ⟨(deg m hm).1,(deg m hm).2,(normal m).mp (supp m (sub hm))⟩,?_⟩
      apply Ideal.Quotient.eq.mpr
      change coneScaleEval x y (g-p) = 0
      rw [map_sub,eqn,sub_self]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p z
    apply Subtype.ext
    exact OAI.QuarticPowerFree.ideal_normal_injective order I p.val
      (fun m hm => (normal m).mpr (p.property hm).2.2) (Ideal.Quotient.eq_zero_iff_mem.mp z)
  rw [← range,LinearMap.finrank_range_of_inj inj]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ T)

private def capped {h : ℕ} (M : ℕ) (x : Fin h → ℕ) : Fin h → Fin (M+1) :=
  fun i => ⟨min (x i) M,by have := min_le_right (x i) M; omega⟩

private def freeIndices {h M : ℕ} (c : Fin h → Fin (M+1)) : Finset (Fin h) :=
  univ.filter fun i => (c i).val = M

private abbrev blockSum {h M : ℕ} (c : Fin h → Fin (M+1)) := ∑ i, (c i).val

private abbrev cappedFibre {h M : ℕ} (c : Fin h → Fin (M+1)) (a : ℕ) :=
  {x : Fin h → ℕ // (∑ i, x i) = a ∧ capped M x = c}

private theorem cap_fibre_count {h M : ℕ} (c : Fin h → Fin (M+1)) (a : ℕ) (large : blockSum c ≤ a) :
    Nat.card (cappedFibre c a) = (freeIndices c).card.multichoose (a-blockSum c) := by
  classical
  let S := freeIndices c
  let extra (v : S → ℕ) (i : Fin h) := if hi : i ∈ S then v ⟨i,hi⟩ else 0
  have sumextra (v : S → ℕ) : ∑ i, extra v i = ∑ i, v i := by
    rw [← sum_subset S.subset_univ (f := extra v) (fun i _ hi => by simp [extra,hi]),← sum_coe_sort]
    apply Finset.sum_congr rfl (fun i _ => by simp [extra,i.property])
  have own (i : Fin h) : i ∈ S ↔ (c i).val = M := by simp [S,freeIndices]
  have split (x : cappedFibre c a) (i : Fin h) :
      x.val i = (c i).val + extra (fun j : S => x.val j-(c j).val) i := by
    have eqn := congrArg (fun f : Fin h → Fin (M+1) => (f i).val) x.property.2
    change min (x.val i) M = (c i).val at eqn
    by_cases hi : i ∈ S
    · simp [extra,hi]; omega
    · have hn := mt (own i).mpr hi
      simp [extra,hi]; omega
  let e : cappedFibre c a ≃ {v : S → ℕ // ∑ i, v i = a-blockSum c} := {
    toFun := fun x => ⟨fun i => x.val i-(c i).val,by
      have sum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => split x i)
      rw [sum_add_distrib,sumextra (fun j : S => x.val j-(c j).val),x.property.1] at sum
      exact Nat.eq_sub_of_add_eq' sum.symm⟩
    invFun := fun v => ⟨fun i => (c i).val + extra v.val i,by
      rw [sum_add_distrib,sumextra,v.property,Nat.add_sub_of_le large],by
      funext i; apply Fin.ext
      change min ((c i).val+extra v.val i) M = (c i).val
      have ci := (c i).isLt
      by_cases hi : i ∈ S
      · rw [(own i).mp hi]; omega
      · simp [extra,hi]; omega⟩
    left_inv := fun x => Subtype.ext (funext (fun i => (split x i).symm))
    right_inv := fun v => Subtype.ext (funext (fun i => by simp [extra,i.property])) }
  rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype S (a-blockSum c)).symm),Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose,Fintype.card_coe]

private instance capFibreFinite {h M : ℕ} (c : Fin h → Fin (M+1)) (a : ℕ) : Finite (cappedFibre c a) := by
  let f (x : cappedFibre c a) (i : Fin h) : Fin (a+1) := ⟨x.val i,by
    have le : x.val i ≤ ∑ j, x.val j := single_le_sum_of_canonicallyOrdered (mem_univ i)
    omega⟩
  exact Finite.of_injective f (fun x y he => Subtype.ext (funext fun i => congrArg (fun v => (v i : ℕ)) he))

private def capAdmissible {h M : ℕ} (S : Finset (ConeExponent h))
    (c : (Fin h → Fin (M+1)) × (Fin h → Fin (M+1))) : Prop :=
  ∀ e ∈ S, ¬ ∀ i, e i ≤ ((Sum.elim c.1 c.2 i).val)

private theorem cap_admissible_iff {h M : ℕ} (S : Finset (ConeExponent h))
    (bound : ∀ e ∈ S, ∀ i, e i ≤ M) (m : ConeExponent h) :
    capAdmissible S (capped M (fun i => m (.inl i)),capped M (fun i => m (.inr i))) ↔
      ∀ e ∈ S, ¬e ≤ m := by
  have cmp (e) (he : e ∈ S) : (∀ i, e i ≤ (Sum.elim (capped M (fun i => m (.inl i)))
      (capped M (fun i => m (.inr i))) i).val) ↔ e ≤ m := by
    change _ ↔ ∀ i, e i ≤ m i
    apply forall_congr'
    rintro (i|i) <;> exact le_min_iff.trans (and_iff_left (bound e he _))
  exact forall_congr' fun e => forall_congr' fun he => not_congr (cmp e he)

private theorem large_free {h M : ℕ} (x : Fin h → ℕ) (large : h*M < ∑ i, x i) :
    (freeIndices (capped M x)).Nonempty := by
  by_contra! empty
  have small (i : Fin h) : x i ≤ M := by
    have ne : min (x i) M ≠ M := fun eqn => Finset.notMem_empty i (empty ▸ mem_filter.mpr ⟨mem_univ _,eqn⟩)
    omega
  exact large.not_ge (by simpa using sum_le_sum (s := univ) (fun i _ => small i))

private theorem cap_count_choose {h M : ℕ} (c : Fin h → Fin (M+1)) (a : ℕ)
    (large : h*M < a) (free : (freeIndices c).Nonempty) :
    Nat.card (cappedFibre c a) = (a-blockSum c+((freeIndices c).card-1)).choose ((freeIndices c).card-1) := by
  have bound : blockSum c ≤ h*M := by
    simpa [blockSum] using Finset.sum_le_sum (s := univ) (fun i _ => Nat.le_of_lt_succ (c i).isLt)
  rw [cap_fibre_count c a (bound.trans large.le),Nat.multichoose_eq]
  have pos := card_pos.mpr free
  rw [show (freeIndices c).card + (a-blockSum c) - 1 = (a-blockSum c) + ((freeIndices c).card-1) by omega,Nat.choose_symm_add]

/-- After a fixed threshold, each standard-monomial exponent lies in exactly
one cell. The unconstrained exponents of its left and right blocks each
give a stars-and-bars count. All summands have coefficient one. -/
theorem coneHilbertCells {h : ℕ} {K : Type*} [Field K] [Algebra ℂ K] (x y : Fin h → K) :
    let I := RingHom.ker (coneScaleEval x y)
    ∃ M N : ℕ, ∃ p q u v : Fin N → ℕ, ∀ a b, M < a → M < b →
      Module.finrank ℂ (coneQuotientPiece I (a,b)) =
        ∑ i, (a-u i+p i).choose (p i) * (b-v i+q i).choose (q i) := by
  classical
  intro I
  obtain ⟨S,count⟩ := coneStandardMonomials x y
  let M := S.sup (fun e => univ.sup (fun i => e i))
  have bound (e) (he : e ∈ S) (i) : e i ≤ M := le_sup_of_le he (le_sup (mem_univ i))
  let C := {c : (Fin h → Fin (M+1)) × (Fin h → Fin (M+1)) //
    capAdmissible S c ∧ (freeIndices c.1).Nonempty ∧ (freeIndices c.2).Nonempty}
  let e := (Fintype.equivFin C).symm
  let p (c : C) := (freeIndices c.val.1).card-1
  let q (c : C) := (freeIndices c.val.2).card-1
  let u (c : C) := blockSum c.val.1
  let v (c : C) := blockSum c.val.2
  refine ⟨h*M,_,p ∘ e,q ∘ e,u ∘ e,v ∘ e,fun a b ha hb => ?_⟩
  let T := {m : ConeExponent h // (∑ i, m (.inl i)) = a ∧ (∑ i, m (.inr i)) = b ∧ ∀ g ∈ S, ¬g ≤ m}
  let F (c : C) := cappedFibre c.val.1 a × cappedFibre c.val.2 b
  let origin (m : T) : C :=
    ⟨(capped M (fun i => m.val (.inl i)),capped M (fun i => m.val (.inr i))),
      (cap_admissible_iff S bound _).mpr m.property.2.2,
      large_free _ (ha.trans_eq m.property.1.symm), large_free _ (hb.trans_eq m.property.2.1.symm)⟩
  let partition : T ≃ Sigma F := {
    toFun := fun m => ⟨origin m,⟨_,m.property.1,rfl⟩,⟨_,m.property.2.1,rfl⟩⟩
    invFun := fun ⟨c,z,w⟩ =>
      let m := Finsupp.equivFunOnFinite.symm (Sum.elim z.val w.val)
      ⟨m,z.property.1,w.property.1,(cap_admissible_iff S bound m).mp (by
        change capAdmissible S (capped M z.val,capped M w.val)
        rw [z.property.2,w.property.2]; exact c.property.1)⟩
    left_inv := fun m => Subtype.ext (Finsupp.ext (by rintro (i|i) <;> rfl))
    right_inv := by
      rintro ⟨⟨⟨c,d⟩,hc⟩,⟨z,hz,cz⟩,⟨w,hw,cw⟩⟩
      change capped M z = c at cz
      change capped M w = d at cw
      subst c; subst d; rfl }
  have fin (c : C) : Finite (F c) := by dsimp [F]; infer_instance
  rw [count,Nat.card_congr partition,Nat.card_sigma]
  apply (Fintype.sum_equiv e.symm _ _ (fun c => ?_))
  simp only [Function.comp_apply,Equiv.apply_symm_apply,F,Nat.card_prod,
    cap_count_choose _ a ha c.property.2.1,cap_count_choose _ b hb c.property.2.2,p,q,u,v]

end
end SquareFreeQuintic
