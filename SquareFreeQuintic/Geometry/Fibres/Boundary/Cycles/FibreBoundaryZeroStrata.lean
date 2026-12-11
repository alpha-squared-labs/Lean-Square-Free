/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Multiplicity.FibreBoundarySpecialization

/-! Dimension and independent coordinates of the zero-product locus. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset
noncomputable section

/-- The nonzero coordinates of a projective block at a field-valued point. -/
def fibreBoundaryLiveSupport {E : Type} [Zero E] (y : Fin 5 → E) : Finset (Fin 5) :=
  open Classical in univ.filter fun i => y i≠0

private theorem support_spec {E : Type} [Zero E] (y : Fin 5 → E) (i : Fin 5) :
    i∈fibreBoundaryLiveSupport y ↔ y i≠0 := by simp [fibreBoundaryLiveSupport]

/-- The surviving affine coordinates of two normalized blocks, with both
projective pivots omitted. -/
def fibreBoundaryLivePair {E : Type} [Zero E] (y z : Fin 5 → E) (p q : Fin 5) :
    ((fibreBoundaryLiveSupport y).erase p : Type) ⊕ ((fibreBoundaryLiveSupport z).erase q : Type) → E :=
  Sum.elim (fun i => y i.val) (fun i => z i.val)

private theorem livePairGenerates {E : Type} [Field E] [Algebra ℂ E]
    (y z : Fin 5 → E) (p q : Fin 5) (yp : y p=1) (zq : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) = ⊤) :
    IntermediateField.adjoin ℂ (Set.range (fibreBoundaryLivePair y z p q))=⊤ := by
  let L := IntermediateField.adjoin ℂ (Set.range (fibreBoundaryLivePair y z p q))
  have block (v : Fin 5 → E) (r : Fin 5) (vr : v r=1)
      (mem : ∀ i : (fibreBoundaryLiveSupport v).erase r, v i.val ∈ L) (i : Fin 5) : v i∈L := by
    by_cases eqn : i=r
    · rw [eqn,vr]; exact one_mem _
    by_cases live : v i=0
    · rw [live]; exact zero_mem _
    exact mem ⟨i,mem_erase.mpr ⟨eqn,(support_spec v i).mpr live⟩⟩
  apply top_unique
  rw [←gen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro a (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact block y p yp (fun k => IntermediateField.subset_adjoin ℂ _ ⟨.inl k,rfl⟩) i
  · exact block z q zq (fun k => IntermediateField.subset_adjoin ℂ _ ⟨.inr k,rfl⟩) i

/-- A zero-product pair has dimension at most three. In dimension
three the two supports are complementary, the base support has one or
two indices, and all surviving affine coordinates are jointly independent. -/
theorem fibreBoundaryZeroProductStrata {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E]
    (x : Fin 5 → K) (p : Fin 5) (units : ∀ i,x i≠0) (e : ℕ) (surface : projectedDegree x 2 e)
    (y z : Fin 5 → E) (spec : fibreBoundaryBaseSpecialization x p y)
    (q : Fin 5) (unit : z q=1) (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) = ⊤)
    (van : ∀ i,y i=0 ∨ z i=0) :
    let S := fibreBoundaryLiveSupport y
    let T := fibreBoundaryLiveSupport z
    Algebra.trdeg ℂ E ≤ 3 ∧ (3 ≤ Algebra.trdeg ℂ E →
      T=Sᶜ ∧ (S.card=1 ∨ S.card=2) ∧ AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q)) := by
  classical
  intro S T
  let I := ((S.erase p : Type) ⊕ (T.erase q : Type))
  let w : I → E := fibreBoundaryLivePair y z p q
  have alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range w)) E := by
    rw [show IntermediateField.adjoin ℂ (Set.range w)=⊤ from livePairGenerates y z p q spec.1 unit gen]
    exact ⟨fun a => isAlgebraic_algebraMap (⟨a,trivial⟩ : (⊤ : IntermediateField ℂ E))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) E := IntermediateField.isAlgebraic_adjoin_iff_top.mp alg
  have rank : Algebra.trdeg ℂ E ≤ (Fintype.card I : Cardinal) := by
    rw [←Cardinal.mk_fintype]
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w)).trans Cardinal.mk_range_le
  have disj : Disjoint S T := Finset.disjoint_left.mpr fun i hy hz =>
    (van i).elim ((support_spec y i).mp hy) ((support_spec z i).mp hz)
  have size : S.card+T.card≤5 := by
    rw [←card_union_of_disjoint disj]
    exact (card_le_card (subset_univ _)).trans_eq (by decide)
  have pm : p∈S := (support_spec y p).mpr (spec.1 ▸ one_ne_zero)
  have qm : q∈T := (support_spec z q).mpr (unit ▸ one_ne_zero)
  have cs := card_erase_add_one pm
  have ct := card_erase_add_one qm
  have count : Fintype.card I=(S.erase p).card+(T.erase q).card := by simp only [I,Fintype.card_sum,Fintype.card_coe]
  have bound : Fintype.card I≤3 := by omega
  refine ⟨rank.trans (by exact_mod_cast bound),fun top => ?_⟩
  have lower : 3≤Fintype.card I := by exact_mod_cast top.trans rank
  have ind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ w
    ((show Cardinal.mk I ≤ 3 by rw [Cardinal.mk_fintype]; exact_mod_cast bound).trans top)).1
  have covers : S∪T=univ := eq_univ_of_card _ (by rw [card_union_of_disjoint disj,Fintype.card_fin]; omega)
  have complement : T=Sᶜ := by
    ext i
    rw [Finset.mem_compl]
    constructor
    · exact fun it is => Finset.disjoint_left.mp disj is it
    · intro is
      have mem : i∈S∪T := covers ▸ mem_univ i
      exact (mem_union.mp mem).resolve_left is
  have baseZero : y q=0 := (van q).resolve_right (unit ▸ one_ne_zero)
  have baseDim := (fibreBoundaryBaseSpecializationRank x p units e surface y spec).2 ⟨q,baseZero⟩
  let v (i : S.erase p) : blockField y := ⟨y i.val,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self _)⟩
  have baseInd : AlgebraicIndependent ℂ v := AlgebraicIndependent.of_comp (blockField y).val
    (ind.comp Sum.inl Sum.inl_injective)
  have maxBase : (S.erase p).card≤1 := by
    have bound := baseInd.cardinalMk_le_trdeg.trans baseDim
    simpa only [Cardinal.mk_fintype,Fintype.card_coe,Nat.cast_le_one] using bound
  exact ⟨complement,by omega,ind⟩

end
end SquareFreeQuintic
