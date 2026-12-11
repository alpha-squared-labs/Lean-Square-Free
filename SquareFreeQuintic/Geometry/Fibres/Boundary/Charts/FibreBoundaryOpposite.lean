/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryGenericChart
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Polynomial.Basic

/-! The generic point on the opposite projective chart of a boundary stratum. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section

/-- In the affine coordinates of the opposite projective space, the generic
point above the centre has prime ideal consisting of the polynomials reducing
coefficientwise to zero. -/
abbrev fibreBoundaryOppositePrime (S σ : Type) [CommRing S] [IsLocalRing S] :
    Ideal (MvPolynomial σ S) := RingHom.ker (MvPolynomial.map (residue S))

instance fibreBoundaryOppositePrimeIsPrime (S σ : Type) [CommRing S] [IsLocalRing S] :
    (fibreBoundaryOppositePrime S σ).IsPrime := RingHom.ker_isPrime _

/-- At the generic opposite point the maximal ideal is extended from the
base. All extended ideal quotients have exactly their original length. -/
theorem fibreBoundaryOppositeLengths {S R σ : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] [Algebra S R] [Algebra (MvPolynomial σ S) R]
    [IsScalarTower S (MvPolynomial σ S) R] [IsLocalization.AtPrime R (fibreBoundaryOppositePrime S σ)] :
    (maximalIdeal S).map (algebraMap S R) = maximalIdeal R ∧
    ∀ I : Ideal S, Module.length R (R ⧸ I.map (algebraMap S R)) = Module.length S (S ⧸ I) := by
  let A := MvPolynomial σ S
  let P := fibreBoundaryOppositePrime S σ
  have ext : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P R,IsScalarTower.algebraMap_eq S A R,← Ideal.map_map]
    congr 1
    change Ideal.map C _ = RingHom.ker (MvPolynomial.map (residue S))
    rw [MvPolynomial.ker_map,IsLocalRing.ker_residue]
  refine ⟨ext,fun I => ?_⟩
  have : IsLocalHom (algebraMap S R) := ((local_hom_tfae _).out 1 3).mpr ext.le
  have : Module.Flat A R := IsLocalization.flat R P.primeCompl
  have : Module.Flat S R := Module.Flat.trans S A R
  have one : Module.length R (R ⧸ maximalIdeal R) = 1 := Module.length_eq_one_iff.mpr
    (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal R).out)
  rw [(Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange,ext,one,mul_one]

/-- The affine coordinate residues on this same local chart are algebraically
independent over the original residue field. One normalized projective
coordinate is implicit. -/
theorem fibreBoundaryOppositeRatios {S R σ : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] [Algebra S R] [Algebra (MvPolynomial σ S) R]
    [IsScalarTower S (MvPolynomial σ S) R] [IsLocalization.AtPrime R (fibreBoundaryOppositePrime S σ)] :
    let f := algebraMap S R
    let localMap := Ideal.map_le_iff_le_comap.mp (fibreBoundaryOppositeLengths (σ := σ) (S := S) (R := R)).1.le
    letI : Algebra (ResidueField S) (ResidueField R) :=
      (Ideal.quotientMap (maximalIdeal R) f localMap).toAlgebra
    AlgebraicIndependent (ResidueField S)
      (fun i : σ => residue R (algebraMap (MvPolynomial σ S) R (X i))) := by
  intro f h
  let k := ResidueField S
  let K := ResidueField R
  let A := MvPolynomial σ S
  let P := fibreBoundaryOppositePrime S σ
  let : Algebra k K := (Ideal.quotientMap (maximalIdeal R) f h).toAlgebra
  let ev := (residue R).comp (algebraMap A R)
  let x (i : σ) := ev (X i)
  let ψ := aeval (R := k) x
  have compatible : ψ.toRingHom.comp (MvPolynomial.map (residue S)) = ev := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ψ ((MvPolynomial.map (residue S)) (C c)) = ev (C c)
      rw [map_C,show ψ (C _) = _ from aeval_C _ _]
      change residue R (f c) = residue R (algebraMap A R (C c))
      exact congrArg (residue R) (IsScalarTower.algebraMap_apply S A R c)
    · intro i
      change ψ ((MvPolynomial.map (residue S)) (X i)) = ev (X i)
      rw [map_X]; exact aeval_X _ _
  apply algebraicIndependent_iff_injective_aeval.mpr
  apply (injective_iff_map_eq_zero ψ).mpr
  intro p hp
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective _ (residue_surjective (R := S)) p
  have van : ev q = 0 := (DFunLike.congr_fun compatible q).symm.trans hp
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P q).mp ((residue_eq_zero_iff _).mp van)

attribute [local instance] Ideal.Quotient.field

/-- On the normalized opposite chart the pivot forms reduce the power of the
maximal ideal. The coefficients here are the actual coordinate functions of
that chart, with the pivot equal to one. -/
theorem fibreBoundaryOppositeReduction {S R : Type} [CommRing S] [IsLocalRing S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra S R] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) S) R] [IsScalarTower S (MvPolynomial (Fin n) S) R]
    [IsLocalization.AtPrime R (fibreBoundaryOppositePrime S (Fin n))]
    (u θ : Fin (n+1) → S) (d s : ℕ) (hd : 0<d) (hs : 0<s) (o j p : Fin (n+1)) (oj : o≠j)
    (gen : maximalIdeal S = Ideal.span (Set.range u))
    (distinct : Function.Injective (residue S ∘ θ))
    (rank : fibreBoundaryTangentRank S + 1 < (n+1 : ℕ)) :
    let f := algebraMap S R
    let A := MvPolynomial (Fin n) S
    let b := p.insertNth (1 : R) (fun i : Fin n => algebraMap A R (X i))
    let Q := Ideal.span (Set.range fun i =>
      (fibreBoundaryPivotForm (f ∘ θ) (fun j => b j^s) d o j i).eval (f ∘ u))
    ∃ c : ℕ,(maximalIdeal R)^(c+d)=Q*(maximalIdeal R)^c := by
  intro f A b Q
  let k := S ⧸ maximalIdeal S
  let K := R ⧸ maximalIdeal R
  let L := AlgebraicClosure K
  have ext := (fibreBoundaryOppositeLengths (σ := Fin n) (S := S) (R := R)).1
  let h := Ideal.map_le_iff_le_comap.mp ext.le
  let : Algebra k K := (Ideal.quotientMap (maximalIdeal R) f h).toAlgebra
  let red := (algebraMap K L).comp (Ideal.Quotient.mk (maximalIdeal R))
  have coeff (v : S) : red (f v) = algebraMap k L (residue S v) := by
    exact (IsScalarTower.algebraMap_apply k K L (residue S v)).symm
  have inside (i) : u i ∈ maximalIdeal S := gen ▸ Ideal.subset_span (Set.mem_range_self i)
  have target : maximalIdeal R ≤ Ideal.span (Set.range (f ∘ u)) := by
    rw [← ext,gen,Ideal.map_span,Set.range_comp]
  apply fibreBoundaryLocalConeReduction f h u (f ∘ θ) b d s hd hs o j p oj inside gen.le target rank
  · exact fun i => ⟨residue S (θ i),(coeff _).symm⟩
  · intro i j eqn
    apply distinct
    apply (algebraMap k L).injective
    exact (coeff _).symm.trans (eqn.trans (coeff _))
  · change red (b p) = 1
    rw [show b p = 1 from Fin.insertNth_apply_same ..,map_one]
  · have ind : AlgebraicIndependent k (fun i : Fin n => Ideal.Quotient.mk (maximalIdeal R) (algebraMap A R (X i))) :=
      fibreBoundaryOppositeRatios (S := S) (R := R) (σ := Fin n)
    let lift := (IsScalarTower.toAlgHom k K L)
    have independent := ind.map' (f := lift) lift.injective
    have eqn : (red ∘ b) ∘ p.succAbove = lift ∘
        (fun i : Fin n => Ideal.Quotient.mk (maximalIdeal R) (algebraMap A R (X i))) := by
      funext i
      change red (b (p.succAbove i)) = _
      rw [show b (p.succAbove i) = _ from Fin.insertNth_apply_succAbove ..]
      rfl
    exact eqn.symm ▸ independent

end
end SquareFreeQuintic
