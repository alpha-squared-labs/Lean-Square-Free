/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairDegree
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.Localization.Colon
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic

/-! Local length and regularity at a reduced projective point of a two-cut section. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset OAI.QuarticPowerFree
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem liftHomogeneousChartMembership (H : Ideal A₅)
    (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H) (p : Fin 5)
    {P : A₅} {d : ℕ} (hd : P.IsHomogeneous d)
    (mem : TauCeti.dehomogenize p P ∈ H.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom) :
    ∃ n : ℕ, X p ^ n * P ∈ H := by
  let δ := TauCeti.dehomogenize (R := ℂ) p
  have onto : Function.Surjective δ := fun Q => ⟨rename p.succAbove Q,TauCeti.dehomogenize_rename_succAbove p Q⟩
  obtain ⟨F,hF,eqn⟩ := (Ideal.mem_map_iff_of_surjective δ.toRingHom onto).mp mem
  let D := max d F.totalDegree
  let G := ∑ j ∈ range (F.totalDegree+1), homogeneousComponent j F * X p ^ (D-j)
  have hG : G.IsHomogeneous D := IsHomogeneous.sum _ _ _ fun j hj => by
    have le : j ≤ D := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (le_max_right ..)
    simpa only [Nat.add_sub_cancel' le] using
      (homogeneousComponent_isHomogeneous j F).mul (isHomogeneous_X_pow p (D-j))
  have memG : G ∈ H := H.sum_mem fun j _ => H.mul_mem_right _ (hom F hF j)
  have dp : (X p ^ (D-d) * P).IsHomogeneous D := by
    have eq : D-d+d = D := Nat.sub_add_cancel (show d ≤ D from le_max_left ..)
    have deg := (isHomogeneous_X_pow p (D-d)).mul hd
    rwa [eq] at deg
  have chartG : δ G = δ P := by
    simp only [G,map_sum,map_mul,map_pow,δ,TauCeti.dehomogenize_X,Fin.insertNth_apply_same,one_pow,mul_one]
    rw [←map_sum,sum_homogeneousComponent]
    exact eqn
  have chartP : δ (X p ^ (D-d) * P) = δ P := by simp [δ]
  exact ⟨D-d,(TauCeti.dehomogenize_injOn p D hG dp (chartG.trans chartP.symm)) ▸ memG⟩

/-- A singleton affine chart identifies the localized homogeneous scheme with
the residue field at the corresponding point cone. -/
theorem fibreCentreReducedPointLocalization (H : Ideal A₅)
    (hom : ∀ P ∈ H, ∀ n, homogeneousComponent n P ∈ H) (p : Fin 5) (z : Fin 4 → ℂ)
    (chart : H.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom = RingHom.ker (aeval (R := ℂ) z).toRingHom) :
    let P := fibreCentreSurfaceIdeal (p.insertNth 1 z)
    let R := Localization.AtPrime P
    H.map (algebraMap A₅ R) = IsLocalRing.maximalIdeal R := by
  intro P R
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let z₀ : V := p.insertNth 1 z
  let ρ := algebraMap A₅ R
  have on : z₀ ∈ zeroLocus ℂ H := by
    intro F hF
    change aeval z₀ F = 0
    rw [←TauCeti.aeval_dehomogenize]
    change δ F ∈ RingHom.ker (aeval (R := ℂ) z).toRingHom
    rw [←chart]
    exact Ideal.mem_map_of_mem δ.toRingHom hF
  have out : X p ∉ P := by
    rw [show P = fibreCentreSurfaceIdeal z₀ from rfl,fibreCentreSurfaceEquation z₀ _ (isHomogeneous_X ..),aeval_X]
    simp [z₀]
  have loc (F : A₅) (hF : F ∈ P) : ρ F ∈ H.map ρ := by
    rw [show ρ F = ∑ j ∈ range (F.totalDegree+1), ρ (homogeneousComponent j F) from
      (congrArg ρ (sum_homogeneousComponent F)).symm.trans (map_sum ρ _ _)]
    apply Ideal.sum_mem
    intro j _
    let G := homogeneousComponent j F
    have vanish : δ G ∈ H.map δ.toRingHom := by
      rw [chart]
      change aeval z (δ G) = 0
      rw [TauCeti.aeval_dehomogenize]
      exact (componentCriterion z₀ F).mp hF j
    obtain ⟨n,mem⟩ := liftHomogeneousChartMembership H hom p (homogeneousComponent_isHomogeneous j F) vanish
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl R H G).mpr
    exact ⟨X p ^ n,P.primeCompl.pow_mem out n,mem⟩
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal P R]
  exact le_antisymm (Ideal.map_mono ((fibreCentreConePointIdeal H hom z₀).mpr on))
    (Ideal.map_le_iff_le_comap.mpr loc)

private theorem cancelOfPrincipalMaximal {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {t : R} (pr : IsLocalRing.maximalIdeal R = Ideal.span {t}) (live : ∀ n : ℕ,t^n ≠ 0)
    (b : R) (hb : b*t = 0) : b = 0 := by
  let m := IsLocalRing.maximalIdeal R
  have inPow (n : ℕ) (a : R) (k : ℕ) (ha : a*t^k = 0) : a ∈ m^n := by
    induction n generalizing a k with
    | zero => simp
    | succ n ih =>
      have am : a ∈ m := (IsLocalRing.mem_maximalIdeal a).mpr fun u => live k
        (u.mul_left_cancel (show a*t^k = a*0 by rwa [mul_zero]))
      rw [show m = Ideal.span {t} from pr,Ideal.mem_span_singleton] at am
      obtain ⟨c,rfl⟩ := am
      have kill : c*t^(k+1) = 0 := by rw [pow_succ',mul_left_comm,←mul_assoc,ha]
      rw [pow_succ']
      have tm : t ∈ m := by change t ∈ IsLocalRing.maximalIdeal R; rw [pr]; exact Ideal.mem_span_singleton_self t
      exact Ideal.mul_mem_mul tm (ih c (k+1) kill)
  have all : b ∈ ⨅ n : ℕ, m^n := Ideal.mem_iInf.mpr fun n => inPow n b 1 (by simpa using hb)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top,Ideal.mem_bot] at all

/-- At a reduced point of the final cut there is no local annihilator for
the last equation if a component of the first cut passes through the point
and the last equation is nonzero on that component. -/
theorem coneReducedCutLocalEuler {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (g f : R) (p : PrimeSpectrum R) (reg : J.colon {g} = J)
    (Q : Ideal R) [Q.IsPrime] (sub : Q ≤ p.asIdeal) (on : J ⊔ Ideal.span {g} ≤ Q) (live : f ∉ Q)
    (reduced : ((J ⊔ Ideal.span {g}) ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime p.asIdeal)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)) :
    conePairLocalEuler J g f p = 1 := by
  let S := Localization.AtPrime p.asIdeal
  let ρ := algebraMap R S
  let M := J ⊔ Ideal.span {g}
  let N := M ⊔ Ideal.span {f}
  let H := M.map ρ
  let B := S ⧸ H
  let π : S →+* B := Ideal.Quotient.mk H
  let t := π (ρ f)
  have proper : H ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    (reduced ▸ Ideal.map_mono (show M ≤ N from le_sup_left))
  let _ : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr proper
  let _ : IsLocalRing B := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have principal : IsLocalRing.maximalIdeal B = Ideal.span {t} := by
    rw [←IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,←reduced]
    change ((M ⊔ Ideal.span {f}).map ρ).map π = _
    rw [Ideal.map_sup,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
    have zero : H.map π = ⊥ := Ideal.map_quotient_self H
    change H.map π ⊔ Ideal.span {π (ρ f)} = _
    rw [zero,bot_sup_eq]
  have dis : Disjoint (p.asIdeal.primeCompl : Set R) (Q : Set R) := Set.disjoint_left.mpr fun _ hx hq => hx (sub hq)
  have qPrime := IsLocalization.isPrime_of_isPrime_disjoint p.asIdeal.primeCompl S Q (inferInstance : Q.IsPrime) dis
  have fOut : ρ f ∉ Q.map ρ := by
    intro hf
    obtain ⟨s,hs,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl S Q f).mp hf
    exact live ((inferInstance : Q.IsPrime).mem_or_mem hm |>.resolve_left (fun h => hs (sub h)))
  have powLive (n : ℕ) : t^n ≠ 0 := by
    intro hz
    rw [show t^n = π ((ρ f)^n) by rw [map_pow]] at hz
    have mem := Ideal.map_mono (f := ρ) on (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact fOut (qPrime.mem_of_pow_mem n mem)
  have localColon : H.colon {ρ f} = H := by
    apply le_antisymm _ Ideal.le_colon
    intro b hb
    have kill : π b * t = 0 := by rw [←map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hb)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (cancelOfPrincipalMaximal principal powLive (π b) kill)
  have col : (M.colon {f}).map ρ = H := by
    rw [←Ideal.colon_span,IsLocalization.map_colon p.asIdeal.primeCompl S M _ (Submodule.fg_span_singleton f),
      Ideal.map_span,Set.image_singleton,Ideal.colon_span]
    exact localColon
  have qlen : coneLocalQuotientLength N p = 1 := by
    change Module.length S (S ⧸ N.map ρ) = 1
    rw [reduced]
    exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal S).out)
  have alen : coneLocalSubquotientLength M (M.colon {f}) p = 0 := by
    change Module.length S (Submodule.map H.mkQ ((M.colon {f}).map ρ)) = 0
    rw [col,Submodule.mkQ_map_self]
    exact Module.length_eq_zero
  rw [conePairLocalEulerOfFirstRegular J g f reg]
  change ((coneLocalQuotientLength N p).toNat : ℤ) - (coneLocalSubquotientLength M (M.colon {f}) p).toNat = 1
  rw [qlen,alen]
  norm_num

end
end SquareFreeQuintic
