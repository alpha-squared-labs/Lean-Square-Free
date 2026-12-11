/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryZeroStrata

/-! Restore the two homogeneous scales on an independent coordinate stratum. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section

/-- The two sets of surviving homogeneous coordinates, with distinct
independent scales in the two blocks. -/
def fibreBoundaryScaledSupport {E : Type} [Field E] (y z : Fin 5 → E) :
    (fibreBoundaryLiveSupport y : Type) ⊕ (fibreBoundaryLiveSupport z : Type) →
      FractionRing (MvPolynomial Bool E) :=
  let a := algebraMap (MvPolynomial Bool E) (FractionRing (MvPolynomial Bool E))
  Sum.elim (fun i => a (C (y i)*X false)) (fun i => a (C (z i)*X true))

/-- Restoring the two projective scales to independent surviving affine
ratios gives independent homogeneous coordinates on both supports jointly. -/
theorem fibreBoundaryScaledSupportIndependent {E : Type} [Field E] [Algebra ℂ E]
    (y z : Fin 5 → E) (p q : Fin 5) (yp : y p=1) (zq : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z)=⊤)
    (ind : AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q)) :
    AlgebraicIndependent ℂ (fibreBoundaryScaledSupport y z) := by
  classical
  let R := MvPolynomial Bool E
  let L := FractionRing R
  let a := algebraMap R L
  let g := IsScalarTower.toAlgHom ℂ E L
  let S := fibreBoundaryLiveSupport y
  let T := fibreBoundaryLiveSupport z
  let w := fibreBoundaryScaledSupport y z
  let U := IntermediateField.adjoin ℂ (Set.range w)
  have yi (i) : i∈S ↔ y i≠0 := by simp [S,fibreBoundaryLiveSupport]
  have zi (i) : i∈T ↔ z i≠0 := by simp [T,fibreBoundaryLiveSupport]
  have sp := (yi p).mpr (yp ▸ one_ne_zero)
  have tq := (zi q).mpr (zq ▸ one_ne_zero)
  have xv (b : Bool) : a (X b)∈U := by
    cases b with
    | false => exact (show w (.inl ⟨p,sp⟩)=a (X false) by change a (C (y p)*X false)=_; rw [yp,map_one,one_mul]) ▸
        IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self _)
    | true => exact (show w (.inr ⟨q,tq⟩)=a (X true) by change a (C (z q)*X true)=_; rw [zq,map_one,one_mul]) ▸
        IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self _)
  have nz (b : Bool) : a (X b)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (X_ne_zero b)
  have base (v : E) : a (C v)=g v := (IsScalarTower.algebraMap_apply E R L v).symm
  have split (v : E) (b : Bool) (hv : a (C v*X b)∈U) : g v∈U := by
    rw [map_mul,base] at hv
    simpa only [mul_div_cancel_right₀ _ (nz b)] using U.div_mem hv (xv b)
  have contained : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z) ≤ U.comap g := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro v (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · by_cases h : y i=0
      · rw [h]; exact zero_mem _
      · exact split _ false (IntermediateField.subset_adjoin ℂ _ ⟨.inl ⟨i,(yi i).mpr h⟩,rfl⟩)
    · by_cases h : z i=0
      · rw [h]; exact zero_mem _
      · exact split _ true (IntermediateField.subset_adjoin ℂ _ ⟨.inr ⟨i,(zi i).mpr h⟩,rfl⟩)
  rw [gen] at contained
  have poly (f : R) : a f∈U := by
    induction f using MvPolynomial.induction_on with
    | C v => rw [base]; exact contained (show v∈(⊤ : IntermediateField ℂ E) from trivial)
    | add f f' u v => rw [map_add]; exact U.add_mem u v
    | mul_X f b mem => rw [map_mul]; exact U.mul_mem mem (xv b)
  have generates : U=⊤ := top_unique fun t _ => by
    obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective R t
    exact U.div_mem (poly f) (poly g)
  have alg : Algebra.IsAlgebraic U L := by
    rw [generates]
    exact ⟨fun t => isAlgebraic_algebraMap (⟨t,trivial⟩ : (⊤ : IntermediateField ℂ L))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) L := IntermediateField.isAlgebraic_adjoin_iff_top.mp alg
  have : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic L (nonZeroDivisors R)
  have rank : Algebra.trdeg ℂ L=Algebra.trdeg ℂ E+2 := by
    rw [←trdeg_add_eq ℂ R,trdeg_eq_zero (R := R),add_zero,←trdeg_add_eq ℂ E (A := R)]
    simp [R,MvPolynomial.trdeg_of_isDomain]
  apply (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ w ?_).1
  rw [rank]
  have sizes : S.card+T.card=(S.erase p).card+(T.erase q).card+2 := by
    have h := card_erase_add_one sp
    have h' := card_erase_add_one tq
    omega
  have lower := ind.cardinalMk_le_trdeg
  simp only [Cardinal.mk_fintype,Fintype.card_sum,Fintype.card_coe,Nat.cast_add] at lower ⊢
  change (S.card:Cardinal)+T.card ≤ _
  rw [←Nat.cast_add,sizes,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add lower (le_refl 2)

end
end SquareFreeQuintic
