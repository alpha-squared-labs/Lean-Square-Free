/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointCone
import all SquareFreeQuintic.Geometry.Cones.Sections.ConeAffineLengths
import all SquareFreeQuintic.Geometry.Cones.Charts.ConeAffineLocal
import all SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreHomogeneousSurface
import all TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-! Local lengths in the ordinary affine chart of a projective point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "B" => Polynomial A₄

private def pointChartScale (p : Fin 5) : A₅ →ₐ[ℂ] B :=
  aeval (fun i => Polynomial.C (TauCeti.dehomogenize p (X i)) * Polynomial.X)

private theorem pointChartScaleForm (p : Fin 5) {F : A₅} {n : ℕ} (hom : F.IsHomogeneous n) :
    pointChartScale p F = Polynomial.C (TauCeti.dehomogenize p F) * Polynomial.X^n := by
  let δ := TauCeti.dehomogenize (R := ℂ) p
  let c := IsScalarTower.toAlgHom ℂ A₄ B
  let y : Fin 5 → A₄ := p.insertNth 1 X
  have coordinates : (fun i => Polynomial.C (δ (X i)) * Polynomial.X) =
      (Polynomial.X : B) • fun i => c (y i) := by
    funext i
    rw [show δ (X i) = y i from TauCeti.dehomogenize_X (R := ℂ) p i]
    exact mul_comm ..
  have eval : aeval (fun i => c (y i)) F = c (δ F) := (comp_aeval_apply _ c F).symm
  change aeval (fun i => Polynomial.C (δ (X i)) * Polynomial.X) F = _
  rw [coordinates,hom.aeval_smul_of_algebra (fun i => c (y i)) (Polynomial.X : B),eval,smul_eq_mul,mul_comm]
  rfl

private theorem pointChartScaleCoefficient (p : Fin 5) (F : A₅) (n : ℕ) :
    (pointChartScale p F).coeff n = TauCeti.dehomogenize p (homogeneousComponent n F) := by
  conv_lhs => rw [←sum_homogeneousComponent F,map_sum,Polynomial.finsetSum_coeff]
  simp only [pointChartScaleForm p (homogeneousComponent_isHomogeneous ..),Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ F.totalDegree
  · simp [sum_ite_eq,mem_range.mpr (Nat.lt_succ_of_le hn)]
  · simp [sum_ite_eq,mem_range,hn,homogeneousComponent_eq_zero n F (lt_of_not_ge hn)]

private theorem pointChartScaleInjective (p : Fin 5) : Function.Injective (pointChartScale p) := by
  intro F G eq
  have vanish : pointChartScale p (F-G) = 0 := by rw [map_sub,eq,sub_self]
  suffices F-G = 0 by exact sub_eq_zero.mp this
  rw [←sum_homogeneousComponent (F-G)]
  apply Finset.sum_eq_zero
  intro n _
  have zero : TauCeti.dehomogenize p (homogeneousComponent n (F-G)) = 0 := by
    rw [←pointChartScaleCoefficient,vanish,Polynomial.coeff_zero]
  exact TauCeti.dehomogenize_injOn p n (homogeneousComponent_isHomogeneous ..) (isHomogeneous_zero ..)
    (zero.trans (map_zero _).symm)

private theorem pointChartScaleClear (p : Fin 5) (F : B) :
    ∃ (n : ℕ) (G : A₅), pointChartScale p G = Polynomial.X^n * F := by
  let e := pointChartScale p
  have pivot : e (X p) = Polynomial.X := by simp [e,pointChartScale]
  induction F using Polynomial.induction_on' with
  | add f g ihf ihg =>
    obtain ⟨n,P,hP⟩ := ihf
    obtain ⟨m,Q,hQ⟩ := ihg
    refine ⟨n+m,(X p)^m*P+(X p)^n*Q,?_⟩
    change e _ = _
    rw [map_add,map_mul,map_mul,map_pow,map_pow,pivot,hP,hQ,pow_add]
    ring
  | monomial i c =>
    obtain ⟨H,hom,val⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq p (p := c) le_rfl
    refine ⟨c.totalDegree,H*(X p)^i,?_⟩
    rw [map_mul,map_pow,show e H = _ from pointChartScaleForm p hom,val,pivot,←Polynomial.C_mul_X_pow_eq_monomial]
    ring

private theorem constantPolynomialLocalLength (Q : PrimeSpectrum A₄) (H K : Ideal A₄) :
    let c : A₄ →+* B := Polynomial.C
    let T : PrimeSpectrum B := ⟨Q.asIdeal.map c, (Ideal.isPrime_map_C_iff_isPrime Q.asIdeal).mpr Q.isPrime⟩
    coneLocalSubquotientLength H K Q = coneLocalSubquotientLength (H.map c) (K.map c) T := by
  intro c T
  have contraction : Q.asIdeal = T.asIdeal.comap c := by
    ext a
    change a ∈ Q.asIdeal ↔ Polynomial.C a ∈ Q.asIdeal.map Polynomial.C
    refine ⟨Ideal.mem_map_of_mem _,fun ha => ?_⟩
    simpa only [Polynomial.coeff_C_zero] using (Ideal.mem_map_C_iff.mp ha) 0
  let _ : Module.Free A₄ B := Module.Free.of_basis (Polynomial.basisMonomials A₄)
  have flat : c.Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A₄ B)
  apply localMappedLength c Q T contraction (flat.localRingHom T.asIdeal Q.asIdeal contraction)
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal Q.asIdeal (Localization.AtPrime Q.asIdeal),
    localImages c Q.asIdeal T.asIdeal contraction,show Ideal.map c Q.asIdeal = T.asIdeal from rfl,
    IsLocalization.AtPrime.map_eq_maximalIdeal]

private theorem pointChartMapEquality (p : Fin 5) (Q : PrimeSpectrum A₄) (I : Ideal A₅)
    (hom : ∀ F ∈ I, ∀ n, homogeneousComponent n F ∈ I) :
    let φ := (pointChartScale p).toRingHom
    let δ := (TauCeti.dehomogenize (R := ℂ) p).toRingHom
    let c : A₄ →+* B := Polynomial.C
    let T := Q.asIdeal.map c
    letI : T.IsPrime := (Ideal.isPrime_map_C_iff_isPrime Q.asIdeal).mpr Q.isPrime
    let l := algebraMap B (Localization.AtPrime T)
    (I.map φ).map l = ((I.map δ).map c).map l := by
  intro φ δ c T l
  have live : Polynomial.X ∉ T := by
    intro h
    have one : (1 : A₄) ∈ Q.asIdeal := by
      simpa using (Ideal.mem_map_C_iff.mp h) 1
    exact Q.isPrime.ne_top (Q.asIdeal.eq_top_of_isUnit_mem one isUnit_one)
  have unit : IsUnit (l Polynomial.X) :=
    IsLocalization.map_units (Localization.AtPrime T) (⟨_,live⟩ : T.primeCompl)
  have equiv (K : Ideal (Localization.AtPrime T)) (F : A₅) {n : ℕ} (deg : F.IsHomogeneous n) :
      l (φ F) ∈ K ↔ l (c (δ F)) ∈ K := by
    rw [show φ F = c (δ F)*Polynomial.X^n from pointChartScaleForm p deg,map_mul,map_pow,
      K.mul_unit_mem_iff_mem (unit.pow n)]
  have gradedLe (K : Ideal A₅) (test : ∀ F (n : ℕ), F.IsHomogeneous n → F∈I → F∈K) : I ≤ K := by
    intro F hF
    rw [←sum_homogeneousComponent F]
    exact K.sum_mem fun n _ => test _ _ (homogeneousComponent_isHomogeneous ..) (hom F hF n)
  simp only [Ideal.map_map]
  apply le_antisymm <;> apply Ideal.map_le_iff_le_comap.mpr <;> apply gradedLe
  · intro F n deg mem
    exact (equiv _ F deg).mpr (Ideal.mem_map_of_mem (l.comp (c.comp δ)) mem)
  · intro F n deg mem
    exact (equiv _ F deg).mp (Ideal.mem_map_of_mem (l.comp φ) mem)

/-- At the ray of a normalized point the homogeneous ideal's localized
quotient has the same length as the dehomogenized ideal at that point. -/
theorem fibreCentrePointChartLength (p : Fin 5) (z : Fin 4 → ℂ) (H : Ideal A₅)
    (hom : ∀ F ∈ H, ∀ n, homogeneousComponent n F ∈ H) :
    let P : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal (p.insertNth 1 z),inferInstance⟩
    let Q : PrimeSpectrum A₄ := ⟨RingHom.ker (aeval (R := ℂ) z).toRingHom,RingHom.ker_isPrime _⟩
    coneLocalQuotientLength H P = coneLocalQuotientLength (H.map (TauCeti.dehomogenize (R := ℂ) p).toRingHom) Q := by
  intro P Q
  let δ := (TauCeti.dehomogenize (R := ℂ) p).toRingHom
  let φ := (pointChartScale p).toRingHom
  let c : A₄ →+* B := Polynomial.C
  let T : PrimeSpectrum B := ⟨Q.asIdeal.map c, (Ideal.isPrime_map_C_iff_isPrime Q.asIdeal).mpr Q.isPrime⟩
  let _ : T.asIdeal.IsPrime := T.isPrime
  let _ : P.asIdeal.IsPrime := P.isPrime
  have contract : P.asIdeal = T.asIdeal.comap φ := by
    ext F
    change F ∈ fibreCentreSurfaceIdeal (p.insertNth 1 z) ↔ φ F ∈ Q.asIdeal.map c
    rw [componentCriterion,Ideal.mem_map_C_iff]
    exact forall_congr' fun n => by
      change _ ↔ (pointChartScale p F).coeff n ∈ Q.asIdeal
      rw [pointChartScaleCoefficient]
      change aeval (p.insertNth 1 z) (homogeneousComponent n F) = 0 ↔
        aeval z (TauCeti.dehomogenize p (homogeneousComponent n F)) = 0
      rw [TauCeti.aeval_dehomogenize]
  have pivot : φ (X p) = Polynomial.X := by simp [φ,pointChartScale]
  have live : φ (X p) ∉ T.asIdeal := by
    rw [pivot]
    intro h
    have coeff := (Ideal.mem_map_C_iff.mp h) 1
    exact T.isPrime.ne_top (T.asIdeal.eq_top_of_isUnit_mem (by
      change (1 : B) ∈ Ideal.map c Q.asIdeal
      exact Ideal.mem_map_of_mem c (by simpa using coeff)) isUnit_one)
  have bij : Function.Bijective (Localization.localRingHom P.asIdeal T.asIdeal φ contract) := by
    have b := localBijective φ (pointChartScaleInjective p) T.asIdeal (X p) live (fun F => by
      obtain ⟨n,G,h⟩ := pointChartScaleClear p F
      exact ⟨n,G,by rw [pivot]; exact h⟩)
    have atContraction (P' : Ideal A₅) [P'.IsPrime] (h : P'=T.asIdeal.comap φ) :
        Function.Bijective (Localization.localRingHom P' T.asIdeal φ h) := by
      subst P'
      exact b
    exact atContraction P.asIdeal contract
  have left := localBijectiveLength φ P T contract bij H ⊤
  have right := constantPolynomialLocalLength Q (H.map δ) ⊤
  dsimp only at right
  rw [fullLength,Ideal.map_top,fullLength] at left right
  have middle : coneLocalQuotientLength (H.map φ) T = coneLocalQuotientLength ((H.map δ).map c) T := by
    let S := Localization.AtPrime T.asIdeal
    let _ : CommRing S := inferInstanceAs (CommRing (Localization.AtPrime T.asIdeal))
    let l := algebraMap B S
    have eq : (H.map φ).map l = ((H.map δ).map c).map l := pointChartMapEquality p Q H hom
    exact congrArg (fun K : Ideal S => Module.length S (S ⧸ K)) eq
  exact left.trans (middle.trans right.symm)

/-- The homogeneous point prime is invariant under nonzero rescaling. -/
theorem fibreCentrePointConeScale (z : Fin 5 → ℂ) {c : ℂ} (live : c ≠ 0) :
    fibreCentreSurfaceIdeal (c • z) = fibreCentreSurfaceIdeal z := by
  ext F
  simp only [componentCriterion,(homogeneousComponent_isHomogeneous _ _).aeval_smul_of_algebra,smul_eq_mul,
    mul_eq_zero,or_iff_right (pow_ne_zero _ live)]

/-- Dividing by a live coordinate gives the identical homogeneous point prime. -/
theorem fibreCentrePointConeNormalize (p : Fin 5) (z : Fin 5 → ℂ) (live : z p ≠ 0) :
    fibreCentreSurfaceIdeal (p.insertNth 1 (fun i => z (p.succAbove i) / z p)) = fibreCentreSurfaceIdeal z := by
  rw [Fin.insertNth_one_div_eq_inv_smul p z live,fibreCentrePointConeScale z (inv_ne_zero live)]

end
end SquareFreeQuintic
