/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonTimeRatio
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic

/-! Vanishing of the time ratio along the residual line of the first plane section. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

set_option maxHeartbeats 1850000 in
/-- The residual line has only the first left coordinate identically
zero. Consequently the time ratio has zero reduction there, as witnessed
by every affine fraction whose denominator survives on that line. -/
theorem cubicCommonTimeRatioZeroOnResidual {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (six : d 1 = 6) (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra A K] [IsScalarTower ℂ A K] [IsFractionRing A K]
    (x : Fin 5 → A) (generates : Function.Surjective (aeval (R := ℂ) x)) (p : Fin 5) (xp : x p = 1)
    (left : ∀ i, algebraMap A K (x i) = D.a i / D.a p)
    (line : A →ₐ[ℂ] Polynomial ℂ) (support : ∀ i, line (x i) = 0 ↔ i = e 0)
    (param : line (x (e 4)) = Polynomial.X) (a b : A) (live : line b ≠ 0)
    (value : cubicTimeRatio D (e 0) (e 4) = algebraMap A K a / algebraMap A K b) :
    line a = 0 := by
  classical
  let P := RingHom.ker line.toRingHom
  let _ : P.IsPrime := RingHom.ker_isPrime line.toRingHom
  let atZero : A →ₐ[ℂ] ℂ := (Polynomial.aeval (0 : ℂ)).comp line
  let M := RingHom.ker atZero.toRingHom
  have Ple : P ≤ M := fun z hz => by
    change Polynomial.aeval (0 : ℂ) (line z) = 0
    rw [show line z = 0 from hz, map_zero]
  have PnotMax : ¬ P.IsMaximal := fun hp => by
    have eq := hp.eq_of_le (RingHom.ker_isPrime atZero.toRingHom).ne_top Ple
    have member : x (e 4) ∈ M := by
      change Polynomial.aeval (0 : ℂ) (line (x (e 4))) = 0
      rw [param, Polynomial.aeval_X]
    have zero : line (x (e 4)) = 0 := (eq.symm ▸ member : x (e 4) ∈ P)
    exact Polynomial.X_ne_zero (param ▸ zero)
  let S := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  let R : Type := S
  let _ : CommRing R := inferInstanceAs (CommRing S)
  let _ : Algebra A R := inferInstanceAs (Algebra A S)
  let _ : Algebra R K := inferInstanceAs (Algebra S K)
  let _ : IsScalarTower A R K := inferInstanceAs (IsScalarTower A S K)
  let _ : IsLocalization.AtPrime R P := Localization.subalgebra.isLocalization_ofField K _ _
  let _ : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  obtain ⟨V, incl, isLocal⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap R K)
  let f : R →+* V := (algebraMap R K).codRestrict V.toSubring incl
  let _ : IsLocalHom f := isLocal
  let u := f.comp (algebraMap A R)
  let _ : Algebra ℂ V := (u.comp (algebraMap ℂ A)).toAlgebra
  let ev : A →ₐ[ℂ] V := { toRingHom := u, commutes' := fun _ => rfl }
  let g : V →ₐ[ℂ] K := {
    toRingHom := V.toSubring.subtype
    commutes' := fun t => by
      change algebraMap R K (algebraMap A R (algebraMap ℂ A t)) = algebraMap ℂ K t
      rw [← IsScalarTower.algebraMap_apply A R K, ← IsScalarTower.algebraMap_apply ℂ A K]
  }
  have ginj : Function.Injective g := Subtype.val_injective
  have fieldValue (z : A) : g (ev z) = algebraMap A K z := (IsScalarTower.algebraMap_apply A R K z).symm
  have localValue (z : A) : ev z ∈ maximalIdeal V ↔ z ∈ P := by
    change algebraMap A R z ∈ (maximalIdeal V).comap f ↔ z ∈ P
    rw [IsLocalRing.maximalIdeal_comap]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff R P z
  let red := IsScalarTower.toAlgHom ℂ V (ResidueField V)
  let res := red.comp ev
  have ker : RingHom.ker res.toRingHom = P := by
    ext z
    exact (residue_eq_zero_iff _).trans (localValue z)
  obtain ⟨j, trans⟩ := affineResidueTranscendental x generates res (ker.symm ▸ PnotMax)
  let w := ev ∘ x
  have wvalues (i : Fin 5) : g (w i) = D.a i / D.a p := (fieldValue _).trans (left i)
  have wsupport (i : Fin 5) : w i ∈ maximalIdeal V ↔ i = e 0 :=
    (localValue _).trans (support i)
  obtain ⟨q, _, largest⟩ := (univ : Finset (Fin 5)).exists_max_image
    (fun i => V.valuation (D.b i)) univ_nonempty
  have yinside (i : Fin 5) : D.b i / D.b q ∈ V := V.mem_of_valuation_le_one _ (by
    rw [Valuation.map_div, div_le_one₀ ((map_ne_zero V.valuation).mpr (D.unitCoords q).2).pos]
    exact largest i (mem_univ i))
  let y (i : Fin 5) : V := ⟨_, yinside i⟩
  have yp : y q = 1 := Subtype.ext (div_self (D.unitCoords _).2)
  have right (i : Fin 5) : g (y i) = D.b i / D.b q := rfl
  have sep (k : Fin 5) (_ : k ≠ (4 : Fin 5)-1) (_ : k ≠ 4) :
      w (e k) ∉ maximalIdeal V ∨ w (e (k+1)) ∉ maximalIdeal V := by
    by_cases h : k = 0
    · subst k
      exact Or.inr ((wsupport _).not.mpr (e.injective.ne (by decide)))
    · exact Or.inl ((wsupport _).not.mpr (e.injective.ne h))
  have yunit := cubicCommonRightUnitOnSeparatedCurve D full.1 mixed six e known g ginj w y p q j 4
    wvalues right (by simp [w, xp]) yp trans sep
  have xunit : IsUnit (w (e 4)) := notMem_maximalIdeal.mp
    ((wsupport _).not.mpr (e.injective.ne (by decide)))
  have den := (xunit.pow 2).mul yunit
  obtain ⟨z, zh, eq⟩ := cubicTimeRatioOfDvd D full.2.2.2 p q g ginj w y wvalues right (e 0) (e 4) den.dvd
  have zm : z ∈ maximalIdeal V := ((maximalIdeal V).unit_mul_mem_iff_mem den).mp (by
    rw [← eq]
    exact (maximalIdeal V).mul_mem_right _ ((maximalIdeal V).pow_mem_of_mem
      ((wsupport _).mpr rfl) 2 (by decide)))
  have bnz : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (fun h => live (h ▸ map_zero line))
  have eq' : ev a = z * ev b := by
    apply ginj
    rw [map_mul, fieldValue, fieldValue, zh, value, div_mul_cancel₀ _ bnz]
  have aP : a ∈ P := (localValue a).mp (by rw [eq']; exact (maximalIdeal V).mul_mem_right _ zm)
  exact aP

end
end SquareFreeQuintic
