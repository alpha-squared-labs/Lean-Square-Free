/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Residues.GridBlockDeterminant
public import SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeColumns
import all SquareFreeQuintic.Determinant.ShortLattice.ShortLatticeBasis
import all SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import all SquareFreeQuintic.Geometry.Charts.ChartProjectedBranch
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HilbertGrowth

/-! Homogeneous columns of the projected determinant, in the original coordinates. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix Module MvPolynomial Submodule OAI.QuarticPowerFree
noncomputable section

/-- The monomial in the new basis, pulled back to the original integral block. -/
def gridBlockShortColumn {R : Type*} [CommRing R] (L : Matrix (Fin 5) (Fin 5) R)
    (e : Fin 5 → ℕ) : MvPolynomial (Fin 5) R :=
  ∏ i, (∑ j, C (L i j)*X j)^e i

theorem gridBlockShortColumnMap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : Matrix (Fin 5) (Fin 5) R) (e : Fin 5 → ℕ) :
    MvPolynomial.map φ (gridBlockShortColumn L e) = gridBlockShortColumn (L.map φ) e := by
  simp [gridBlockShortColumn]

theorem gridBlockShortColumnDegree {R : Type*} [CommRing R] (L : Matrix (Fin 5) (Fin 5) R)
    (e : Fin 5 → ℕ) : (gridBlockShortColumn L e).IsHomogeneous (∑ i, e i) := by
  have h (i : Fin 5) : (∑ j, C (L i j)*X j : MvPolynomial (Fin 5) R).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X R j).C_mul _
  unfold gridBlockShortColumn
  exact IsHomogeneous.prod univ _ e (fun i _ => by simpa using (h i).pow (e i))

theorem gridBlockShortColumnEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : Matrix (Fin 5) (Fin 5) R) (e : Fin 5 → ℕ) (x : Fin 5 → S) :
    eval₂ φ x (gridBlockShortColumn L e) = ∏ i, ((L.map φ).mulVec x i)^e i := by
  change eval₂Hom φ x _ = _
  simp [gridBlockShortColumn,Matrix.mulVec,dotProduct]

/-- The homogeneous short monomials yield all the affine sections of
degree at most D after dehomogenizing on the original axis. Any number
of independent columns up to the actual Hilbert count can be selected. -/
theorem gridBlockShortColumnFamily (J : Ideal (MvPolynomial (Fin 4) ℂ)) [J.IsPrime]
    (a : Fin 5) (L : Matrix (Fin 5) (Fin 5) ℂ) (unit : IsUnit L.det) (D ℓ : ℕ)
    (size : ℓ ≤ finrank ℂ ((totalSpace D).map (Ideal.Quotient.mkₐ ℂ J).toLinearMap)) :
    ∃ e : Fin ℓ → Fin 5 → ℕ, (∀ j, (∑ i, e j i) = D) ∧
      LinearIndependent ℂ (fun j => Ideal.Quotient.mk J (gridBlockAxisSection a (gridBlockShortColumn L (e j)))) := by
  classical
  let F := FractionRing (MvPolynomial (Fin 4) ℂ ⧸ J)
  let z : Fin 4 → F := genericPoint J
  let raw : Fin 5 → F := Fin.cases 1 z
  let x : Fin 5 → F := raw ∘ Equiv.swap 0 a
  let y : Fin 5 → F := (L.map (algebraMap ℂ F)).mulVec x
  let A : Finset (Fin 5 → ℕ) := Finset.Nat.antidiagonalTuple 5 D
  let f (e : A) := aeval z (gridBlockAxisSection a (gridBlockShortColumn L e.val))
  have values (e : A) : f e = ∏ i, y i^(e.val i) := by
    let q : Fin 5 → MvPolynomial (Fin 4) ℂ := Fin.cases 1 X ∘ Equiv.swap 0 a
    have comp : (aeval z).comp (aeval q) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,aeval_X,q,x,raw,Function.comp_apply]
      cases Equiv.swap 0 a i using Fin.cases <;> simp
    change ((aeval z).comp (aeval q)) (gridBlockShortColumn L e.val) = _
    rw [comp,aeval_def,gridBlockShortColumnEval]
  have range (w : Fin 5 → F) :
      biMonomialValues w (fun _ => 1) D 0 = productsOfLength w D := by
    ext r
    constructor
    · rintro ⟨m,n,deg,_,rfl⟩
      exact (product_count w D _).mpr ⟨m,deg,by simp⟩
    · intro hr
      obtain ⟨m,deg,rfl⟩ := (product_count w D r).mp hr
      exact ⟨m,0,deg,by simp,by simp⟩
  have fy : Set.range f = productsOfLength y D := by
    ext w
    constructor
    · rintro ⟨e,rfl⟩
      exact (product_count y D _).mpr ⟨e.val,Finset.Nat.mem_antidiagonalTuple.mp e.property,(values e).symm⟩
    · intro h
      obtain ⟨m,deg,value⟩ := (product_count y D w).mp h
      exact ⟨⟨m,Finset.Nat.mem_antidiagonalTuple.mpr deg⟩,(values _).trans value⟩
  have xr : Set.range x = Set.range raw := (Equiv.swap 0 a).surjective.range_comp raw
  have sp : span ℂ (Set.range f) = span ℂ (biMonomialValues raw (fun _ => 1) D 0) := by
    rw [fy,← range y,biMonomialSpanPowers,biMonomialSpanPowers,spanMatrixRows L unit x,xr]
  let q := Ideal.Quotient.mkₐ ℂ J
  let g := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 4) ℂ ⧸ J) F
  have comp : aeval z = g.comp q := aeval_genericPoint J
  have inj : Function.Injective g := IsFractionRing.injective _ _
  let _ : Module.Finite ℂ (span ℂ (Set.range f)) := Module.Finite.span_of_finite _ (Set.finite_range f)
  have count : finrank ℂ (span ℂ (Set.range f)) =
      finrank ℂ ((totalSpace D).map q.toLinearMap) := by
    rw [sp,show finrank ℂ (span ℂ (biMonomialValues raw (fun _ => 1) D 0)) =
      finrank ℂ ((totalSpace D).map (aeval z).toLinearMap) from chartAffineBlockHilbert z D,
      comp,AlgHom.comp_toLinearMap,Submodule.map_comp]
    exact ((Submodule.equivMapOfInjective g.toLinearMap inj _).finrank_eq).symm
  obtain ⟨col,mem,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range f)
  choose pick eqn using mem
  let j : Fin ℓ ↪ Fin (finrank ℂ (span ℂ (Set.range f))) := Fin.castLEEmb (size.trans_eq count.symm)
  refine ⟨fun t => (pick (j t)).val,fun t => Finset.Nat.mem_antidiagonalTuple.mp (pick (j t)).property,?_⟩
  apply LinearIndependent.of_comp g.toLinearMap
  have eq : (fun t : Fin ℓ => g (q (gridBlockAxisSection a (gridBlockShortColumn L (pick (j t)).val)))) = col ∘ j :=
    funext fun t => (DFunLike.congr_fun comp _).symm.trans (eqn (j t))
  change LinearIndependent ℂ (fun t : Fin ℓ => g (q (gridBlockAxisSection a (gridBlockShortColumn L (pick (j t)).val))))
  rw [eq]
  exact ind.comp j j.injective

end
end SquareFreeQuintic
