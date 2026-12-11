/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryScaledSupport
public import SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundaryComponentDegrees

/-! The Hilbert function at the generic point of a coordinate boundary component. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter
open scoped Topology
noncomputable section

private def indexEmbedding {E : Type} [Zero E] {v : Fin 5 → E} {r : ℕ}
    (ι : Fin (r+1) ≃ fibreBoundaryLiveSupport v) : Fin (r+1) ↪ Fin 5 :=
  ι.toEmbedding.trans (Function.Embedding.subtype _)

private theorem onBlock {E L R : Type} [Field E] [Field L] [CommRing R] (g : E →+* L)
    (v : Fin 5 → E) {r : ℕ} (ι : Fin (r+1) ≃ fibreBoundaryLiveSupport v) (t : L)
    (f : MvPolynomial (Fin (r+1)) R → L) (zero : f 0=0)
    (values : ∀ i,f (X i)=t*g (v (ι i).val)) (i : Fin 5) :
    f (fibreBoundaryCoordinateBlock R (indexEmbedding ι) i)=t*g (v i) := by
  classical
  by_cases live : i∈fibreBoundaryLiveSupport v
  · obtain ⟨j,hj⟩ := ι.surjective ⟨i,live⟩
    have e : indexEmbedding ι j=i := congrArg Subtype.val hj
    rw [←e,fibreBoundaryCoordinateBlock,(indexEmbedding ι).injective.extend_apply]
    exact values j
  · have absent : i∉Set.range (indexEmbedding ι) := fun ⟨j,hj⟩ => live (hj ▸ (ι j).property)
    have dead : v i=0 := by simpa [fibreBoundaryLiveSupport] using live
    rw [fibreBoundaryCoordinateBlock,Function.extend_apply' _ _ _ absent,zero,dead,map_zero,mul_zero]

/-- The bidegree piece of the actual generic boundary point is the
product of the two full homogeneous monomial counts. No change of
pivots or extension of the coefficient field alters the result. -/
theorem fibreBoundaryGenericStratumHilbert {E : Type} [Field E] [Algebra ℂ E]
    (y z : Fin 5 → E) (p q : Fin 5) (yp : y p=1) (zq : z q=1)
    (gen : IntermediateField.adjoin ℂ (Set.range y ∪ Set.range z)=⊤)
    (ind : AlgebraicIndependent ℂ (fibreBoundaryLivePair y z p q)) {r s : ℕ}
    (ι : Fin (r+1) ≃ fibreBoundaryLiveSupport y) (κ : Fin (s+1) ≃ fibreBoundaryLiveSupport z)
    (A B : ℕ) : biHilbert y z A B=(A+r).choose r*(B+s).choose s := by
  let R := MvPolynomial Bool E
  let L := FractionRing R
  let a := algebraMap R L
  let g := IsScalarTower.toAlgHom ℂ E L
  let w := fibreBoundaryScaledSupport y z
  let idx := (Equiv.sumCongr κ ι).trans (Equiv.sumComm _ _)
  let raw := aeval (R := ℂ) (w ∘ idx)
  have ri : Function.Injective raw := algebraicIndependent_iff_injective_aeval.mp
    ((fibreBoundaryScaledSupportIndependent y z p q yp zq gen ind).comp idx idx.injective)
  let eqv := sumAlgEquiv ℂ (Fin (s+1)) (Fin (r+1))
  let f := raw.comp eqv.symm.toAlgHom
  let t (b : Bool) := a (X b)
  have nt (b : Bool) : t b≠0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (X_ne_zero b)
  have base (v : E) : a (C v)=g v := (IsScalarTower.algebraMap_apply E R L v).symm
  have fx (j) : f (C (X j))=t false*g (y (ι j).val) := by
    change raw (eqv.symm (C (X j)))=_
    rw [show eqv.symm (C (X j))=X (.inr j) from sumAlgEquiv_symm_C_X ..]
    change aeval (w ∘ idx) (X (.inr j))=_
    rw [aeval_X]
    change a (C (y (ι j).val)*X false)=_
    rw [map_mul,base,mul_comm]
  have fz (j) : f (X j)=t true*g (z (κ j).val) := by
    change raw (eqv.symm (X j))=_
    rw [show eqv.symm (X j)=X (.inl j) from sumAlgEquiv_symm_X ..]
    change aeval (w ∘ idx) (X (.inl j))=_
    rw [aeval_X]
    change a (C (z (κ j).val)*X true)=_
    rw [map_mul,base,mul_comm]
  have ordinary := biHilbertScaledImage g g.injective y z (g ∘ y) (g ∘ z) 1 1 one_ne_zero one_ne_zero
    (fun i => (one_mul _).symm) (fun i => (one_mul _).symm) A B
  have homogeneous := biHilbertScaledImage f (ri.comp eqv.symm.injective)
    (C ∘ fibreBoundaryCoordinateBlock ℂ (indexEmbedding ι))
    (fibreBoundaryCoordinateBlock (MvPolynomial (Fin (r+1)) ℂ) (indexEmbedding κ))
    (g ∘ y) (g ∘ z) (t false) (t true) (nt false) (nt true)
    (onBlock g.toRingHom y ι _ (f ∘ C) (by simp) fx)
    (onBlock g.toRingHom z κ _ f (map_zero _) fz) A B
  exact ordinary.trans (homogeneous.symm.trans (fibreBoundaryCoordinatePairHilbert (indexEmbedding ι) (indexEmbedding κ) A B))

end
end SquareFreeQuintic
