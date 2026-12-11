/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbert
public import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.Tactic

/-! Specialization of truncated transverse intersection algebras
along a fixed coordinate line, as used for the point factor. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial TensorProduct
noncomputable section

/-- Truncating the normal coordinates makes the family finite over the
line parameter, even when the original family is not finite. -/
theorem fibreCentreFiniteJet {R : Type*} [CommRing R] {r : ℕ} (I : Ideal (MvPolynomial (Fin r) R)) (n : ℕ) :
    Module.Finite R (MvPolynomial (Fin r) R ⧸ (I ⊔ fibreCentreOrigin r R^n)) := by
  let V := restrictTotalDegree (Fin r) R n
  let : Module.Finite R V := Module.Finite.of_basis (basisRestrictTotalDegree (Fin r) R n)
  let q := Ideal.Quotient.mkₐ R (I ⊔ fibreCentreOrigin r R^n)
  apply Module.Finite.of_surjective (q.toLinearMap.comp V.subtype)
  apply LinearMap.range_eq_top.mp
  rw [LinearMap.range_comp,Submodule.range_subtype]
  exact fibreCentreJetSpan I n

private theorem jetBaseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {r : ℕ} (I : Ideal (MvPolynomial (Fin r) R)) (n : ℕ) :
    (I ⊔ fibreCentreOrigin r R^n).map (map (algebraMap R S)) =
      I.map (map (algebraMap R S)) ⊔ fibreCentreOrigin r S^n := by
  rw [Ideal.map_sup,Ideal.map_pow,fibreCentreOrigin,Ideal.map_span,←Set.range_comp]
  simp [Function.comp_def,fibreCentreOrigin]

/-- Over a principal ideal domain, for any specialization of the line parameter, the local truncated
intersection dimension is at least its generic value. Take `R=ℂ[t]`,
`F=ℂ(t)`, and specialize `t` to the coordinate of the slicing point.
The ideal can include the extra transverse linear equation. -/
theorem fibreCentreSpecializedJet {R F K : Type*} [CommRing R] [Field F] [Field K]
    [IsDomain R] [IsPrincipalIdealRing R] [Algebra R F] [IsFractionRing R F] [Algebra R K]
    {r : ℕ} (I : Ideal (MvPolynomial (Fin r) R)) (n : ℕ) :
    Module.finrank F (MvPolynomial (Fin r) F ⧸ (I.map (map (algebraMap R F)) ⊔ fibreCentreOrigin r F^n)) ≤
    Module.finrank K (MvPolynomial (Fin r) K ⧸ (I.map (map (algebraMap R K)) ⊔ fibreCentreOrigin r K^n)) := by
  let J := I ⊔ fibreCentreOrigin r R^n
  let M := MvPolynomial (Fin r) R ⧸ J
  let : Module.Finite R M := fibreCentreFiniteJet I n
  have lower : Module.finrank F (F ⊗[R] M) ≤ Module.finrank K (K ⊗[R] M) := by
    let T := Submodule.torsion R M
    let g := TensorProduct.mk R F M 1
    let : IsLocalizedModule (nonZeroDivisors R) g :=
      (isLocalizedModule_iff_isBaseChange _ F g).mpr (TensorProduct.isBaseChange ..)
    calc
      Module.finrank F (F ⊗[R] M) = Module.finrank R (F ⊗[R] M) := IsFractionRing.finrank_right_eq R F _
      _ = Module.finrank R M := IsLocalizedModule.finrank_eq _ g le_rfl
      _ = Module.finrank R (M ⧸ T) := (finrank_quotient_eq_of_le_torsion (M' := T) le_rfl).symm
      _ = Module.finrank K (K ⊗[R] (M ⧸ T)) := Module.finrank_baseChange.symm
      _ ≤ Module.finrank K (K ⊗[R] M) :=
        LinearMap.finrank_le_finrank_of_surjective (T.mkQ.baseChange_surjective K T.mkQ_surjective)
  rw [←jetBaseChange (S := F) I n,←jetBaseChange (S := K) I n]
  exact ((J.tensorQuotientMvPolynomialEquiv (B := F)).toLinearEquiv.finrank_eq.symm.le.trans lower).trans
    (J.tensorQuotientMvPolynomialEquiv (B := K)).toLinearEquiv.finrank_eq.le

end
end SquareFreeQuintic
