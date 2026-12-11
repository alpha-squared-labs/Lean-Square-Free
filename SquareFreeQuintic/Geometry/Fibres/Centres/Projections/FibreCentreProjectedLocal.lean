/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreVertexTransport
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.Tactic

/-! Identify the actual dehomogenized local ring inside the function field of the graph. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial IsLocalRing
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ

/-- Changing the pivot of the normalized left block preserves its function field. -/
theorem fibreCentreProjectedChartGenerates {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (one : x 0 = 1) (gen : blockField x = ⊤) (p : Fin 5) (xp : x p ≠ 0) :
    IntermediateField.adjoin ℂ (Set.range fun j : Fin 4 => x (p.succAbove j) / x p) = ⊤ := by
  let y (j : Fin 4) := x (p.succAbove j) / x p
  let E := IntermediateField.adjoin ℂ (Set.range y)
  have mem (i : Fin 5) : x i / x p ∈ E := by
    cases i using Fin.succAboveCases p with
    | x => rw [div_self xp]; exact E.one_mem
    | p j => exact IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)
  apply top_unique
  rw [←gen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have h := E.div_mem (mem i) (mem 0)
  rwa [div_div_div_cancel_right₀ xp,one,div_one] at h

/-- When the affine ratios generate the actual function field, evaluation
identifies it with the fraction field of the dehomogenized chart. -/
theorem fibreCentreProjectedChartField {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (xp : x p ≠ 0)
    (gen : IntermediateField.adjoin ℂ (Set.range fun j : Fin 4 => x (p.succAbove j) / x p) = ⊤) :
    let S := (fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    ∃ e : (A₄ ⧸ S) →ₐ[ℂ] K, (∀ F : A₄, e (Ideal.Quotient.mk S F) =
      aeval (fun j => x (p.succAbove j) / x p) F) ∧ Function.Injective e ∧
      letI := e.toRingHom.toAlgebra
      IsFractionRing (A₄ ⧸ S) K := by
  intro S
  let y (j : Fin 4) := x (p.succAbove j) / x p
  let v := aeval (R := ℂ) y
  have kernel : S = RingHom.ker v.toRingHom := fibreCentreProjectedChartKernel x p xp
  let e := Ideal.Quotient.liftₐ S v kernel.le
  have eval (F : A₄) : e (Ideal.Quotient.mk S F) = v F := rfl
  have inj : Function.Injective e := RingHom.lift_injective_of_ker_le_ideal S _ kernel.symm.le
  refine ⟨e,eval,inj,?_⟩
  let _ : Algebra (A₄ ⧸ S) K := e.toRingHom.toAlgebra
  let _ : FaithfulSMul (A₄ ⧸ S) K := (faithfulSMul_iff_algebraMap_injective (A₄ ⧸ S) K).mpr inj
  apply IsFractionRing.of_field
  intro t
  obtain ⟨a,b,eq⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y t).mp (gen ▸ IntermediateField.mem_top)
  exact ⟨Ideal.Quotient.mk S a,Ideal.Quotient.mk S b,eq⟩

set_option maxHeartbeats 900000 in
/-- The closed-point local ring, realized as a normal local subring of the
actual graph field, contains the left ratios with the prescribed residues. -/
theorem fibreCentreProjectedLocalChart {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (xp : x p ≠ 0) (z : Fin 4 → ℂ)
    (on : (fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (gen : IntermediateField.adjoin ℂ (Set.range fun j : Fin 4 => x (p.succAbove j) / x p) = ⊤) :
    let J := fibreCentreSurfaceIdeal x
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let M := fibreCentreClosedChartPoint S z on
    IsIntegrallyClosed (Localization.AtPrime M.asIdeal) →
    ∃ (R : LocalSubring K) (a : Algebra ℂ R.toSubring),
      letI := a
      IsScalarTower ℂ R.toSubring K ∧ IsIntegrallyClosedIn R.toSubring K ∧
      ∃ (u : Fin 5 → R.toSubring) (E : Localization.AtPrime M.asIdeal ≃+* R.toSubring),
        (∀ i, (u i : K) = x i / x p) ∧
        (∀ i, u i - algebraMap ℂ R.toSubring ((p.insertNth (α := fun _ => ℂ) 1 z) i) ∈ maximalIdeal R.toSubring) ∧
        ∀ F : A₄, (E (algebraMap (A₄ ⧸ S) (Localization.AtPrime M.asIdeal)
          (Ideal.Quotient.mk S F)) : K) = aeval (fun j => x (p.succAbove j) / x p) F := by
  intro J S M normal
  let A := A₄ ⧸ S
  obtain ⟨e,eval,_,fraction⟩ := fibreCentreProjectedChartField x p xp gen
  let _ : Algebra A K := e.toRingHom.toAlgebra
  let _ : IsFractionRing A K := fraction
  let _ : S.IsPrime := by
    change ((fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom).IsPrime
    rw [fibreCentreProjectedChartKernel x p xp]
    exact RingHom.ker_isPrime _
  let _ : IsDomain A := inferInstanceAs (IsDomain (A₄ ⧸ S))
  let T := Localization.subalgebra.ofField K M.asIdeal.primeCompl M.asIdeal.primeCompl_le_nonZeroDivisors
  let _ : IsLocalization.AtPrime T M.asIdeal := Localization.subalgebra.isLocalization_ofField K _ _
  let loc := IsLocalization.AtPrime.isLocalRing T M.asIdeal
  let R : LocalSubring K := {toSubring := T.toSubring, isLocalRing := loc}
  let q := Ideal.Quotient.mkₐ ℂ S
  let a : Algebra ℂ R.toSubring := ((algebraMap A T).comp (algebraMap ℂ A)).toAlgebra
  let _ : Algebra ℂ R.toSubring := a
  let _ : IsFractionRing R.toSubring K := Localization.subalgebra.isFractionRing_ofField K
    M.asIdeal.primeCompl M.asIdeal.primeCompl_le_nonZeroDivisors
  let E : (Localization.AtPrime M.asIdeal) ≃ₐ[A] T := Localization.algEquiv M.asIdeal.primeCompl T
  let _ : IsIntegrallyClosed R.toSubring :=
    @IsIntegrallyClosed.of_equiv (Localization.AtPrime M.asIdeal) R.toSubring _ _ E.toRingEquiv normal
  have tower : IsScalarTower ℂ R.toSubring K := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  let u : Fin 5 → R.toSubring := p.insertNth (α := fun _ => R.toSubring) 1 (fun j => algebraMap A T (q (X j)))
  refine ⟨R,a,tower,(isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance,u,E.toRingEquiv,?_,?_,?_⟩
  · intro i
    cases i using Fin.succAboveCases p with
    | x => simp [u,xp]
    | p j =>
      rw [show u (p.succAbove j) = algebraMap A T (q (X j)) from Fin.insertNth_apply_succAbove ..]
      change e (Ideal.Quotient.mk S (X j)) = _
      exact (eval (X j)).trans (aeval_X _ _)
  · intro i
    cases i using Fin.succAboveCases p with
    | x => simp [u]
    | p j =>
      have m : q (X j - C (z j)) ∈ M.asIdeal :=
        (fibreCentreClosedChartPoint_mk S z on _).mpr (by simp)
      have hm := Ideal.mem_map_of_mem (algebraMap A T) m
      have scalar : q (C (z j)) = algebraMap ℂ A (z j) := q.commutes _
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal M.asIdeal T,map_sub,map_sub,scalar] at hm
      simp only [u,Fin.insertNth_apply_succAbove]
      change (algebraMap A T) (q (X j)) - (algebraMap A T) (algebraMap ℂ A (z j)) ∈ maximalIdeal T
      exact hm
  · intro F
    change ((E (algebraMap A (Localization.AtPrime M.asIdeal) (Ideal.Quotient.mk S F)) : T) : K) = _
    exact (congrArg Subtype.val (E.toAlgHom.commutes (Ideal.Quotient.mk S F))).trans (eval F)

/-- The closed-point local ring inside the function field contains the
left ratios with the prescribed residues. -/
theorem fibreCentreProjectedLocalNormal {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (p : Fin 5) (xp : x p ≠ 0) (z : Fin 4 → ℂ)
    (on : (fibreCentreSurfaceIdeal x).map (TauCeti.dehomogenize (R := ℂ) p).toRingHom ≤
      RingHom.ker (aeval (R := ℂ) z).toRingHom)
    (gen : IntermediateField.adjoin ℂ (Set.range fun j : Fin 4 => x (p.succAbove j) / x p) = ⊤) :
    let J := fibreCentreSurfaceIdeal x
    let S := J.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let M := fibreCentreClosedChartPoint S z on
    IsIntegrallyClosed (Localization.AtPrime M.asIdeal) →
    ∃ (R : LocalSubring K) (a : Algebra ℂ R.toSubring),
      letI := a
      IsScalarTower ℂ R.toSubring K ∧ IsIntegrallyClosedIn R.toSubring K ∧
      ∃ u : Fin 5 → R.toSubring, (∀ i, (u i : K) = x i / x p) ∧
        ∀ i, u i - algebraMap ℂ R.toSubring ((p.insertNth (α := fun _ => ℂ) 1 z) i) ∈ maximalIdeal R.toSubring := by
  intro J S M normal
  obtain ⟨R,a,tower,closed,u,_,coords,residues,_⟩ :=
    fibreCentreProjectedLocalChart x p xp z on gen normal
  exact ⟨R,a,tower,closed,u,coords,residues⟩

end
end SquareFreeQuintic
