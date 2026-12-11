/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseDerivatives
import Mathlib.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

/-! A coordinate section through a quadric centre, projected from that centre. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 3) ℂ
local notation "P" => Fin 2 → ℂ
local notation "U" => Polynomial ℂ

private def conicLead (h : Fin 2) (b : ℂ) (u : P) : U :=
  Polynomial.C (u 1) + Polynomial.C (if h = 1 then b else 0) * Polynomial.X

private def conicOffset (h : Fin 2) (b : ℂ) (u : P) : U :=
  Polynomial.C (u 0) + Polynomial.C (if h = 0 then b else 0) * Polynomial.X

private abbrev onFirstAxis : U →ₐ[ℂ] A := Polynomial.toMvPolynomial (0 : Fin 2)

private theorem centredConicForm (h : Fin 2) (b : ℂ) (u : P) :
    quadricCentredForm h b u =
      onFirstAxis (conicLead h b u) * X 1 + X 0 * onFirstAxis (conicOffset h b u) := by
  fin_cases h <;> simp [quadricCentredForm, conicLead, conicOffset] <;> ring

private theorem centredConicPrime (h : Fin 2) (b : ℂ) (u : P) (first : u 1 ≠ 0)
    (both : h = 1 → u 0 ≠ 0) : Prime (quadricCentredForm h b u) := by
  let E := (Polynomial.Bivariate.equivMvPolynomial ℂ).symm
  have axis (g : U) : E (onFirstAxis g) = Polynomial.C g := by
    have m : E.toAlgHom.comp onFirstAxis = (Polynomial.CAlgHom : U →ₐ[ℂ] Polynomial U) := by
      apply Polynomial.algHom_ext
      change E (onFirstAxis Polynomial.X) = _
      simp [E]
    exact AlgHom.congr_fun m g
  have form : E (quadricCentredForm h b u) =
      Polynomial.C (conicLead h b u) * Polynomial.X +
        Polynomial.C (Polynomial.X * conicOffset h b u) := by
    rw [centredConicForm]
    simp [map_add, map_mul, axis, E]
  have lead : conicLead h b u ≠ 0 := by
    intro z
    have ev := congrArg (Polynomial.eval 0) z
    exact first (by simpa [conicLead] using ev)
  have cop : IsRelPrime (conicLead h b u) (Polynomial.X * conicOffset h b u) := by
    apply IsRelPrime.mul_right
    · apply IsRelPrime.symm
      apply (Polynomial.prime_X : Prime (Polynomial.X : U)).irreducible.isRelPrime_iff_not_dvd.mpr
      rw [Polynomial.X_dvd_iff]
      simpa [conicLead] using first
    · fin_cases h
      · simpa [conicLead] using ((IsUnit.mk0 _ first).map Polynomial.C).isRelPrime_left
          (y := conicOffset 0 b u)
      · simpa [conicOffset] using ((IsUnit.mk0 _ (both rfl)).map Polynomial.C).isRelPrime_right
          (x := conicLead 1 b u)
  apply (MulEquiv.prime_iff E.toMulEquiv).mp
  change Prime (E (quadricCentredForm h b u))
  rw [form]
  exact (Polynomial.irreducible_C_mul_X_add_C lead cop).prime

private theorem conicPointNonzero (h : Fin 2) (b : ℂ) (u y : P) (first : u 1 ≠ 0)
    (both : h = 1 → u 0 ≠ 0) (zero : eval y (quadricCentredForm h b u) = 0) :
    (conicLead h b u).eval (y 0) ≠ 0 ∧ (y ≠ 0 → y 0 ≠ 0) := by
  have axis (g : U) : eval y (onFirstAxis g) = g.eval (y 0) :=
    MvPolynomial.eval_toMvPolynomial y (0 : Fin 2) g
  rw [centredConicForm, map_add, map_mul, map_mul, axis, axis, eval_X, eval_X] at zero
  have lead₀ : (conicLead h b u).eval 0 = u 1 := by simp [conicLead]
  refine ⟨?_, fun ne z => ?_⟩
  · intro e
    have xzero : y 0 = 0 := by
      fin_cases h
      · exact (first (by simpa [conicLead] using e)).elim
      · have vanish := zero
        rw [e, zero_mul, zero_add] at vanish
        apply (mul_eq_zero.mp vanish).resolve_right
        simpa [conicOffset] using both (by rfl)
    exact first (by rwa [xzero, lead₀] at e)
  · have yy : y 1 = 0 := by
      rw [z, zero_mul, add_zero, lead₀] at zero
      exact (mul_eq_zero.mp zero).resolve_left first
    exact ne (funext fun j => by fin_cases j <;> assumption)

private theorem conicPointWithAxis (h : Fin 2) (b : ℂ) (u : P) (t : ℂ)
    (live : (conicLead h b u).eval t ≠ 0) :
    ∃ y : P, y 0 = t ∧ eval y (quadricCentredForm h b u) = 0 := by
  let y : P := ![t,-(t*(conicOffset h b u).eval t)/(conicLead h b u).eval t]
  have axis (g : U) : eval y (onFirstAxis g) = g.eval (y 0) :=
    MvPolynomial.eval_toMvPolynomial y (0 : Fin 2) g
  refine ⟨y,rfl,?_⟩
  rw [centredConicForm, map_add, map_mul, map_mul, axis, axis, eval_X, eval_X]
  change (conicLead h b u).eval t * (-(t * (conicOffset h b u).eval t) /
    (conicLead h b u).eval t) + t * (conicOffset h b u).eval t = 0
  field_simp
  ring

private def projectedConicForms (h : Fin 2) (b : Fin 3 → ℂ) (u : Fin 3 → P)
    (i j : Fin 3) : U :=
  conicLead h (b i) (u i) * conicOffset h (b j) (u j) -
    conicOffset h (b i) (u i) * conicLead h (b j) (u j)

private theorem projectedConicFormsLinear (h : Fin 2) (b : Fin 3 → ℂ) (u : Fin 3 → P)
    (i : Fin 3) : ∃ c v : Fin 3 → ℂ, c i = 0 ∧ v i = 0 ∧
      ∀ j, projectedConicForms h b u i j = Polynomial.C (c j) + Polynomial.C (v j) * Polynomial.X := by
  let c (j : Fin 3) := u i 1 * u j 0 - u i 0 * u j 1
  let v (j : Fin 3) := if h = 0 then u i 1 * b j - b i * u j 1 else
    b i * u j 0 - u i 0 * b j
  refine ⟨c,v,by simp [c,mul_comm],by simp [v,mul_comm],fun j => ?_⟩
  fin_cases h <;> simp [projectedConicForms, conicLead, conicOffset, c, v, map_sub, map_mul] <;> ring

private theorem projectedConicIdentity (h : Fin 2) (b : Fin 3 → ℂ) (u : Fin 3 → P)
    (i j : Fin 3) :
    onFirstAxis (conicLead h (b i) (u i)) * quadricCentredForm h (b j) (u j) =
      X 0 * onFirstAxis (projectedConicForms h b u i j) +
        onFirstAxis (conicLead h (b j) (u j)) * quadricCentredForm h (b i) (u i) := by
  rw [centredConicForm, centredConicForm]
  simp only [projectedConicForms, map_sub, map_mul]
  ring

private theorem projectedConicEval {R : Type*} [CommRing R] [Algebra ℂ R]
    (φ : A →ₐ[ℂ] R) (h : Fin 2) (b : Fin 3 → ℂ) (u : Fin 3 → P) (i : Fin 3)
    (zero : φ (quadricCentredForm h (b i) (u i)) = 0)
    {H : B} {m : ℕ} (hom : H.IsHomogeneous m) :
    φ (onFirstAxis (conicLead h (b i) (u i))) ^ m *
      φ (aeval (fun j => quadricCentredForm h (b j) (u j)) H) =
      φ (X 0) ^ m * φ (onFirstAxis (aeval (projectedConicForms h b u i) H)) := by
  have coords (j : Fin 3) := congrArg φ (projectedConicIdentity h b u i j)
  simp only [map_add, map_mul, zero, mul_zero, add_zero] at coords
  have eq := congrArg (fun z : Fin 3 → R => aeval z H) (funext coords)
  change aeval (φ (onFirstAxis (conicLead h (b i) (u i))) •
    (fun j => φ (quadricCentredForm h (b j) (u j)))) H =
    aeval (φ (X 0) • (fun j => φ (onFirstAxis (projectedConicForms h b u i j)))) H at eq
  rw [hom.aeval_smul_of_algebra, hom.aeval_smul_of_algebra] at eq
  simpa only [comp_aeval_apply, AlgHom.comp_apply, Pi.smul_apply, smul_eq_mul] using eq

private theorem lineSpansFromTwoPoints (c v : Fin 3 → ℂ) (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ci : c i = 0) (vi : v i = 0)
    (s t : ℂ) (sj : c j + v j*s = 0) (sk : c k + v k*s ≠ 0)
    (tj : c j + v j*t ≠ 0) (tk : c k + v k*t = 0)
    (z : Fin 3 → ℂ) (zi : z i = 0) :
    ∃ a b : ℂ, z = a • c+b • v := by
  let α := z j/(c j+v j*t)
  let β := z k/(c k+v k*s)
  refine ⟨α+β,α*t+β*s,?_⟩
  funext l
  change z l = (α+β)*c l+(α*t+β*s)*v l
  rw [show (α+β)*c l+(α*t+β*s)*v l = α*(c l+v l*t)+β*(c l+v l*s) by ring]
  have mem : l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  rcases mem with rfl | rfl | rfl
  · simp [zi,ci,vi]
  · rw [sj,mul_zero,add_zero,div_mul_cancel₀ _ tj]
  · rw [tk,mul_zero,zero_add,div_mul_cancel₀ _ sk]

private theorem projectedConicLineFaithful (c v : Fin 3 → ℂ) (i : Fin 3)
    (spans : ∀ z : Fin 3 → ℂ, z i = 0 → ∃ a b : ℂ, z = a • c+b • v)
    {H : B} {m : ℕ} (hom : H.IsHomogeneous m)
    (vanish : aeval (fun j => Polynomial.C (c j) + Polynomial.C (v j)*Polynomial.X) H = 0) :
    X i ∣ H := by
  let I : Ideal B := Ideal.span {X i}
  have pr : Prime (X i : B) := MvPolynomial.prime_X
  have dead (t : ℂ) : eval (fun j => c j+v j*t) H = 0 := by
    have e := congrArg (Polynomial.aeval t) vanish
    rw [map_zero,comp_aeval_apply] at e
    rw [← aeval_eq_eval]
    have vals (j : Fin 3) :
        Polynomial.aeval t (Polynomial.C (c j)+Polynomial.C (v j)*Polynomial.X)=c j+v j*t := by
      rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]
      simp only [Algebra.algebraMap_self,RingHom.id_apply]
    simpa only [vals] using e
  have atInfinity : eval v H = 0 := by
    rw [← coeff_aeval_C_add_C_mul_X_of_isHomogeneous hom c, vanish, Polynomial.coeff_zero]
  have mem : H ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    have zi : z i = 0 := by simpa using hz _ (Ideal.mem_span_singleton_self (X i))
    obtain ⟨s,t,rfl⟩ := spans z zi
    change eval (s • c+t • v) H = 0
    by_cases hs : s = 0
    · simp [hs, hom.eval_smul, atInfinity]
    · have eq : s • c+t • v = s • (fun j => c j+v j*(t/s)) := by
        funext j
        change s*c j+t*v j = s*(c j+v j*(t/s))
        field_simp
      rw [eq, hom.eval_smul, dead, mul_zero]
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp mem
  exact pr.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hn)

end
end SquareFreeQuintic
