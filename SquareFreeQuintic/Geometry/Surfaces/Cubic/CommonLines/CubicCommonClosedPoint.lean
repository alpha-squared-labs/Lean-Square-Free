/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Lines.SurfaceLineRestriction
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonAffinePivot
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonTimePole
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import Mathlib.Tactic

/-! Extending the time ratio across a smooth closed point of the common line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset IsLocalRing MvPolynomial
noncomputable section

set_option maxHeartbeats 850000 in
/-- At a smooth closed point of a surface, regularity at the nonzero
smaller primes gives a fraction with denominator nonzero at the point. -/
theorem fractionRegularAtSmoothSurfacePoint {A K : Type} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (M : Ideal A) [M.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime M)] (height : M.height = 2) (f : K)
    (regular : ∀ P : Ideal A, P.IsPrime → P < M → P ≠ ⊥ →
      ∃ a b : A, b ∉ P ∧ f = algebraMap A K a / algebraMap A K b) :
    ∃ a b : A, b ∉ M ∧ f = algebraMap A K a / algebraMap A K b := by
  let S := Localization.subalgebra.ofField K M.primeCompl M.primeCompl_le_nonZeroDivisors
  let R : Type := S
  let _ : CommRing R := inferInstanceAs (CommRing S)
  let _ : IsDomain R := inferInstanceAs (IsDomain S)
  let _ : Algebra A R := inferInstanceAs (Algebra A S)
  let _ : IsLocalization.AtPrime R M := Localization.subalgebra.isLocalization_ofField K _ _
  let _ : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R M
  let E := IsLocalization.algEquiv M.primeCompl (Localization.AtPrime M) R
  let _ : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv E.toRingEquiv
  let _ : IsScalarTower A R K := inferInstanceAs (IsScalarTower A S K)
  let m := maximalIdeal R
  have mh : m.height = 2 := by
    have ht : (m.height : WithBot ℕ∞) = ringKrullDim R :=
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M R, height] at ht
    exact WithBot.coe_injective ht
  have notField : ¬ IsField R := by
    rw [isField_iff_maximalIdeal_eq]
    intro bot
    have zero : m.height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr bot
    rw [mh] at zero
    exact (by decide : (2 : ℕ∞) ≠ 0) zero
  obtain ⟨u, um, u2⟩ := exists_mem_notMem_of_lt ((maximalIdeal_sq_lt_maximalIdeal R).mpr notField)
  have une : u ≠ 0 := fun h => u2 (by rw [h]; exact Ideal.zero_mem _)
  have up : Prime u := (Ideal.span_singleton_prime une).mp
    (TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq um u2)
  have strict : Ideal.span {u} < m := by
    apply lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr um))
    intro eq
    have le := Ideal.height_span_singleton_le_one (fun h => (notMem_maximalIdeal.mpr h) um)
    rw [eq, mh] at le
    exact (by decide : ¬((2 : ℕ∞) ≤ 1)) le
  obtain ⟨v, vm, vout⟩ := exists_mem_notMem_of_lt strict
  have localRegular (Q : Ideal R) (prime : Q.IsPrime) (lt : Q < m) :
      ∃ b : R, b ∉ Q ∧ algebraMap R K b * f ∈ (algebraMap R K).range := by
    by_cases bot : Q = ⊥
    · obtain ⟨a, b, bnz, hb⟩ := IsFractionRing.div_surjective R f
      have nonzero := nonZeroDivisors.ne_zero bnz
      refine ⟨b, fun h => nonzero (Ideal.mem_bot.mp (bot ▸ h)), a, ?_⟩
      rw [← hb, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr nonzero)]
    · let P := Q.comap (algebraMap A R)
      have Pprime : P.IsPrime := prime.comap _
      have mapP : P.map (algebraMap A R) = Q := IsLocalization.map_under M.primeCompl R Q
      have Ple : P ≤ M := fun t ht =>
        (IsLocalization.AtPrime.to_map_mem_maximal_iff R M t).mp (lt.le ht)
      have Pstrict : P < M := lt_of_le_of_ne Ple fun eq => lt.ne (by
        rw [eq, IsLocalization.AtPrime.map_eq_maximalIdeal M R] at mapP
        exact mapP.symm)
      have Pnonzero : P ≠ ⊥ := fun eq => bot (by rw [eq, Ideal.map_bot] at mapP; exact mapP.symm)
      obtain ⟨a, b, bP, hf⟩ := regular P Pprime Pstrict Pnonzero
      have nonzero : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (fun h => bP (h ▸ Ideal.zero_mem _))
      refine ⟨algebraMap A R b, bP, algebraMap A R a, ?_⟩
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hf,
        mul_div_cancel₀ _ nonzero]
  obtain ⟨t, ht⟩ := fractionRegularAtLinePoint u v up (fun h => vout (Ideal.mem_span_singleton.mpr h))
    um vm f localRegular
  have inside : f ∈ S := ht ▸ (show (t : K) ∈ S from t.property)
  obtain ⟨a, b, hb, hf⟩ := inside
  exact ⟨a, b, hb, by simpa only [div_eq_mul_inv] using hf⟩

set_option maxHeartbeats 1850000 in
/-- In either actual affine chart, a smooth point on the first common
line has a representative of the time ratio with nonvanishing denominator. -/
theorem cubicCommonTimeRatioAtSmoothPoint {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (six : d 1 = 6) (e : Equiv.Perm (Fin 5)) (known : CubicCommonRightSectionLayers D e)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (F : MvPolynomial (Fin 4) ℂ)
    (sections : ∀ k : Fin 5, ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      ∀ z : Fin 5 → ℂ, z (e k) = 0 → (∑ t, c t * z t = 0) →
        aeval (z ∘ cubicCommonPlaneCoordinates e) F =
          z (e (k+1)) * z (e (k+4)) * (A * z (e (k+2)) + B * z (e (k+3))))
    (p : Fin 4) (chart : CubicCommonAffineChart D e c F p)
    (line : CubicCommonPivotRing F p →ₐ[ℂ] Polynomial ℂ)
    (line₀ : line (cubicCommonPivotCoordinates e c F p (e 0)) = 0)
    (line₁ : line (cubicCommonPivotCoordinates e c F p (e 1)) = 0)
    (parameter : ∃ t, line t = Polynomial.X) (u : ℂ)
    (j : Fin 3) (deriv : (line (Ideal.Quotient.mk (cubicCommonPivotIdeal F p)
      (pderiv j (TauCeti.dehomogenize p F)))).eval u ≠ 0) :
    let A := CubicCommonPivotRing F p
    let _ : Algebra A K := chart.fieldAlgebra
    ∃ a b : A, (line b).eval u ≠ 0 ∧
      cubicTimeRatio D (e 0) (e 4) = algebraMap A K a / algebraMap A K b := by
  intro A aK
  let _ : IsDomain A := chart.domain
  let _ : IsScalarTower ℂ A K := chart.tower
  let _ : IsFractionRing A K := chart.fraction
  let I := cubicCommonPivotIdeal F p
  let G := TauCeti.dehomogenize p F
  let x := cubicCommonPivotCoordinates e c F p
  let atPoint : A →ₐ[ℂ] ℂ := (Polynomial.aeval u).comp line
  have evalAt (t : A) : atPoint t = (line t).eval u := by
    simp only [atPoint, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
  have z₀ : atPoint (x (e 0)) = 0 := by rw [evalAt, line₀, Polynomial.eval_zero]
  have z₁ : atPoint (x (e 1)) = 0 := by rw [evalAt, line₁, Polynomial.eval_zero]
  let M := RingHom.ker atPoint.toRingHom
  let _ : M.IsMaximal := RingHom.ker_isMaximal_of_surjective atPoint.toRingHom
    (fun t => ⟨algebraMap ℂ A t, by simp⟩)
  let mPrime : M.IsPrime := RingHom.ker_isPrime atPoint.toRingHom
  let _ : M.IsPrime := mPrime
  let _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp chart.domain
  let _ : (Ideal.span {G}).IsPrime := ‹I.IsPrime›
  have Gnz : G ≠ 0 := fun h => deriv (by
    change (line (Ideal.Quotient.mk I (pderiv j G))).eval u = 0
    rw [h, map_zero, map_zero, map_zero, Polynomial.eval_zero])
  have Mupper : M.height ≤ 2 := by
    have dim : ringKrullDim A + 1 ≤ 3 := by
      change ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {G}) + 1 ≤ 3
      exact (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero Gnz)).trans_eq
        (by simp [ringKrullDim_eq_zero_of_field])
    have upper : ((M.height + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 + 1 : ℕ∞) : WithBot ℕ∞) := by
      calc
        _ = (M.height : WithBot ℕ∞) + 1 := by simp
        _ ≤ 3 := (show (M.height : WithBot ℕ∞) + 1 ≤ ringKrullDim A + 1 from by
          gcongr
          exact Ideal.height_le_ringKrullDim_of_isPrime).trans dim
        _ = _ := by decide
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp (WithBot.coe_le_coe.mp upper)
  let Q := RingHom.ker line.toRingHom
  let _ : Q.IsPrime := RingHom.ker_isPrime line.toRingHom
  have Qle : Q ≤ M := fun t ht => by
    change atPoint t = 0
    rw [evalAt, show line t = 0 from ht, Polynomial.eval_zero]
  have Qstrict : Q < M := by
    apply lt_of_le_of_ne Qle
    intro eq
    obtain ⟨t, ht⟩ := parameter
    let a : A := t - algebraMap ℂ A u
    have va : line a = Polynomial.X - Polynomial.C u := by
      dsimp only [a]
      rw [map_sub, ht, AlgHom.commutes, Polynomial.algebraMap_eq]
    have aM : a ∈ M := by
      change atPoint a = 0
      rw [evalAt, va, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    have aQ' : a ∈ Q := eq.symm ▸ aM
    have aQ : line a = 0 := aQ'
    rw [va] at aQ
    have coeff := congrArg (fun q : Polynomial ℂ => q.coeff 1) aQ
    simp at coeff
  have Qnz : Q ≠ ⊥ := fun eq => by
    have h : x (e 0) = 0 := Ideal.mem_bot.mp (eq ▸ (show x (e 0) ∈ Q from line₀))
    have val := chart.values (e 0)
    change algebraMap A K (x (e 0)) = _ at val
    rw [h, map_zero] at val
    exact div_ne_zero (D.unitCoords _).1 (D.unitCoords _).1 val.symm
  have Mheight : M.height = 2 := by
    have pos : 1 ≤ Q.height := Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr Qnz)
    have lb : 2 ≤ Q.height + 1 := by
      calc
        2 = (1 : ℕ∞) + 1 := by decide
        _ ≤ _ := by gcongr
    exact le_antisymm Mupper (lb.trans (Ideal.height_add_one_le_of_lt_of_isPrime Qstrict))
  have derivₘ : pderiv j G ∉ M.comap (Ideal.Quotient.mk I) := by
    change atPoint (Ideal.Quotient.mk I (pderiv j G)) ≠ 0
    rw [evalAt]
    exact deriv
  let M' : Ideal (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {G}) := M
  let _ : M'.IsPrime := mPrime
  let _ : IsRegularLocalRing (Localization.AtPrime M) :=
    Ideal.isRegularLocalRing_localization_of_derivation_notMem (f := G) M' (D := pderiv j) derivₘ
  obtain ⟨xp, linear, cubic, generates⟩ := cubicCommonPivotCoordinates_spec e c (live _) F p
  have regAtPrime (P : Ideal A) (hP : P.IsPrime) (hlt : P < M) (nonzero : P ≠ ⊥) :
      ∃ a b : A, b ∉ P ∧ cubicTimeRatio D (e 0) (e 4) = algebraMap A K a / algebraMap A K b := by
    let _ : P.IsPrime := hP
    have ht₁ : P.height = 1 := by
      have upper := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [Mheight, (by decide : (2 : ℕ∞) = 1+1)] at upper
      exact le_antisymm ((ENat.add_le_add_iff_right (by simp)).mp upper)
        (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr nonzero))
    have derivₚ : pderiv j G ∉ P.comap (Ideal.Quotient.mk I) := fun h => derivₘ (hlt.le h)
    let P' : Ideal (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {G}) := P
    let _ : P'.IsPrime := hP
    let _ : IsDiscreteValuationRing (Localization.AtPrime P) :=
      hypersurfaceHeightOneDvr G P' ht₁ j derivₚ
    let S := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
    let R : Type := S
    let _ : CommRing R := inferInstanceAs (CommRing S)
    let _ : IsDomain R := inferInstanceAs (IsDomain S)
    let _ : Algebra A R := inferInstanceAs (Algebra A S)
    let _ : Algebra R K := inferInstanceAs (Algebra S K)
    let _ : IsLocalization.AtPrime R P := Localization.subalgebra.isLocalization_ofField K _ _
    let _ : IsFractionRing R K := inferInstanceAs (IsFractionRing S K)
    let E := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) R
    let _ : IsDiscreteValuationRing R :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing E.toRingEquiv
    let _ : Algebra ℂ R := ((algebraMap A R).comp (algebraMap ℂ A)).toAlgebra
    let _ : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := A) (A := R) (fun _ => rfl)
    let _ : IsScalarTower ℂ R K := IsScalarTower.of_algebraMap_eq (fun t => by
      change algebraMap ℂ K t = algebraMap R K (algebraMap A R (algebraMap ℂ A t))
      rw [← IsScalarTower.algebraMap_apply A R K, ← IsScalarTower.algebraMap_apply ℂ A K])
    have ratios (i : Fin 5) : algebraMap R K (algebraMap A R (x i)) =
        D.a i / D.a (cubicCommonPlaneCoordinates e p) := by
      rw [← IsScalarTower.algebraMap_apply A R K]
      exact chart.values i
    have notMax : ¬ P.IsMaximal := fun h => hlt.ne (h.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hlt.le)
    obtain ⟨t, ht⟩ := cubicCommonTimeRatioNoPoleAtPrime D full mixed six e known c live F sections P
      notMax x generates (cubicCommonPlaneCoordinates e p) xp ratios linear cubic atPoint hlt.le z₀ z₁
    have inside : cubicTimeRatio D (e 0) (e 4) ∈ S := ht ▸ (show (t : K) ∈ S from t.property)
    obtain ⟨a, b, bP, eq⟩ := inside
    exact ⟨a, b, bP, by simpa only [div_eq_mul_inv] using eq⟩
  obtain ⟨a, b, bM, eq⟩ := fractionRegularAtSmoothSurfacePoint M Mheight _ regAtPrime
  change atPoint b ≠ 0 at bM
  rw [evalAt] at bM
  exact ⟨a, b, bM, eq⟩

end
end SquareFreeQuintic
