/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryLocalChart
public import TauCeti.RingTheory.ReesAlgebra.Extended
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! The special fibre of the extended Rees algebra bounds the dimension of
the tangent cone, including at singular points of the base surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section


private theorem independentWithSpecializationParameter {k A B ι : Type}
    [Field k] [CommRing A] [IsDomain A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x : ι → A) (h : AlgebraicIndependent k (f ∘ x))
    (t : A) (nt : t ≠ 0) (ht : f t = 0) :
    AlgebraicIndependent k (fun i : Option ι => i.elim t x) := by
  let S := Algebra.adjoin k (Set.range x)
  have hx := AlgebraicIndependent.of_comp f h
  have faithful : Function.Injective (f.comp S.val) := by
    intro a b eqn
    obtain ⟨p,rfl⟩ := hx.aevalEquiv.surjective a
    obtain ⟨q,rfl⟩ := hx.aevalEquiv.surjective b
    apply congrArg hx.aevalEquiv
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    change f (aeval x p) = f (aeval x q) at eqn
    simpa only [Function.comp_def,MvPolynomial.comp_aeval_apply] using eqn
  apply (hx.option_iff_transcendental t).mpr
  intro alg
  obtain ⟨p,nc,zero⟩ := alg.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero nt)
  let g := (f.comp S.val).toRingHom
  have spec := Polynomial.map_aeval_eq_aeval_map (R := S) (T := B)
    (ψ := f.toRingHom) (φ := g) (by ext a; rfl) p t
  rw [zero,map_zero,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,ht,Polynomial.aeval_def,Polynomial.eval₂_at_zero,Polynomial.coeff_map] at spec
  exact nc (faithful (show (f.comp S.val) (p.coeff 0) = (f.comp S.val) 0 by simpa [g] using spec.symm))

private theorem laurentDimension (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] : Algebra.trdeg k (LaurentPolynomial R) = Algebra.trdeg k R + 1 := by
  have faithful : FaithfulSMul (Polynomial R) (LaurentPolynomial R) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr Polynomial.toLaurent_injective
  have : Algebra.IsAlgebraic (Polynomial R) (LaurentPolynomial R) :=
    IsLocalization.isAlgebraic _ (Submonoid.powers Polynomial.X)
  have : IsScalarTower k (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k R (Polynomial R),
        LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.algebraMap_eq,Polynomial.toLaurent_C]
      rfl
  have ambient := trdeg_add_eq k (Polynomial R) (A := LaurentPolynomial R)
  rw [trdeg_eq_zero (R := Polynomial R),add_zero,← trdeg_add_eq k R (A := Polynomial R),
    Polynomial.trdeg_of_isDomain] at ambient
  exact ambient.symm

private theorem specializationRank {k A B : Type} [Field k] [CommRing A] [IsDomain A]
    [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (surj : Function.Surjective f)
    (t : A) (nt : t ≠ 0) (ht : f t = 0) (d : Cardinal) (bound : Algebra.trdeg k A ≤ d+1) :
    Algebra.trdeg k B ≤ d := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun ⟨s,hs⟩ => ?_
  let x (a : s) := Function.invFun f a
  have ind : AlgebraicIndependent k (f ∘ x) := by
    have values : (f ∘ x) = (Subtype.val : s → _) := funext fun a => Function.invFun_eq (surj _)
    exact values.symm ▸ hs
  have more := independentWithSpecializationParameter f x ind t nt ht
  exact Cardinal.add_one_le_add_one_iff.mp
    ((Cardinal.mk_option.symm.le.trans more.cardinalMk_le_trdeg).trans bound)

private theorem specialFibreDimension {k R Q G : Type} [Field k] [CommRing R] [IsDomain R]
    [CommRing Q] [Nontrivial Q] [CommRing G] [Algebra k R] [Algebra R Q] [Algebra k Q]
    [IsScalarTower k R Q] [Algebra R G] [Algebra Q G] [IsScalarTower R Q G]
    [FaithfulSMul Q G] (I : Ideal R) (symbol : I.extendedReesAlgebra →ₐ[R] G)
    (surj : Function.Surjective symbol) (ht : symbol (Ideal.extendedReesAlgebra.tInv I) = 0) :
    Algebra.trdeg k Q + Algebra.trdeg Q G ≤ Algebra.trdeg k R := by
  let : Algebra k G := ((algebraMap R G).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R G := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k Q G := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k R Q]
    exact IsScalarTower.algebraMap_apply R Q G _
  let E := I.extendedReesAlgebra
  let f := symbol.restrictScalars k
  let t := Ideal.extendedReesAlgebra.tInv I
  have nt : t ≠ 0 := by
    intro ht
    have e := congrArg Subtype.val ht
    rw [show (t : LaurentPolynomial R) = _ from Ideal.extendedReesAlgebra.coe_tInv I] at e
    exact (LaurentPolynomial.isUnit_T (R := R) (-1)).ne_zero e
  apply (trdeg_add_le (R := k) (S := Q) (A := G)).trans
  apply specializationRank f surj t nt ht
  let inc : E →ₐ[k] LaurentPolynomial R := I.extendedReesAlgebra.val.restrictScalars k
  exact (trdeg_le_of_injective inc Subtype.val_injective).trans (laurentDimension k R).le

/-- Transcendence degree of a local tangent cone over its residue field. -/
abbrev fibreBoundaryTangentRank (R : Type) [CommRing R] [IsLocalRing R] : Cardinal :=
  let m := IsLocalRing.maximalIdeal R
  Algebra.trdeg (R ⧸ m) m.AssociatedGraded

/-- Over a field, the transcendence degrees of the residue field and of the
local tangent cone over that residue field sum to at most the transcendence
degree of the domain. The tangent cone may be nonreduced. -/
theorem fibreBoundaryConeDimension {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra k R] : Algebra.trdeg k (IsLocalRing.ResidueField R) +
      fibreBoundaryTangentRank R ≤ Algebra.trdeg k R := by
  let m := IsLocalRing.maximalIdeal R
  have : FaithfulSMul (R ⧸ m) m.AssociatedGraded := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (Ideal.AssociatedGraded.algebraMap_quotient_injective (I := m))
  exact specialFibreDimension (k := k) (Q := R ⧸ m) m (Ideal.extendedReesAlgebra.toAssociatedGraded m)
    (Ideal.extendedReesAlgebra.toAssociatedGraded_surjective m) (Ideal.extendedReesAlgebra.toAssociatedGraded_tInv m)

/-- For the generic point of a coordinate stratum on an integral affine chart,
the surviving coordinates and the tangent cone over the residue field together
have at most the transcendence degree of the original chart. -/
theorem fibreBoundaryChartConeDimension {k σ : Type} [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (s : Set σ)
    (contains : I ≤ Ideal.span ((X : σ → MvPolynomial σ k) '' s)) :
    let A := MvPolynomial σ k ⧸ I
    let P := (Ideal.span ((X : σ → MvPolynomial σ k) '' s)).map (Ideal.Quotient.mk I)
    letI := (fibreBoundaryChartStratum I s contains).1
    let R := Localization.AtPrime P
    (Nat.card {i : σ // i ∉ s} : Cardinal) + fibreBoundaryTangentRank R ≤ Algebra.trdeg k A := by
  intro A P R
  have inst : P.IsPrime := (fibreBoundaryChartStratum I s contains).1
  let κ := IsLocalRing.ResidueField R
  have alg : Algebra.IsAlgebraic A R := IsLocalization.isAlgebraic R P.primeCompl
  have rank := trdeg_add_eq k A (A := R)
  rw [(trdeg_eq_zero_iff (R := A) (A := R)).mpr alg,add_zero] at rank
  have dim := fibreBoundaryConeDimension (k := k) (R := R)
  obtain ⟨e⟩ := fibreBoundaryChartResidueField I s contains
  let V := MvPolynomial {i : σ // i ∉ s} k
  have algV : Algebra.IsAlgebraic V (FractionRing V) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors V)
  have res := trdeg_add_eq k V (A := FractionRing V)
  rw [(trdeg_eq_zero_iff (R := V) (A := FractionRing V)).mpr algV,add_zero] at res
  classical
  let _ := Fintype.ofFinite {i : σ // i ∉ s}
  have vars : Algebra.trdeg k V = (Nat.card {i : σ // i ∉ s} : Cardinal) := by
    simp only [V,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_natCast,
      Nat.card_eq_fintype_card]
  have residue : Algebra.trdeg k κ = (Nat.card {i : σ // i ∉ s} : Cardinal) :=
    e.trdeg_eq.trans (res.symm.trans vars)
  rwa [residue,←rank] at dim

end
end SquareFreeQuintic
