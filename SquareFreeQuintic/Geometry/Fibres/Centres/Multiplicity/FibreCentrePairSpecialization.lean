/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentrePointChart
public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentrePointJet
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePairSamuel
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentrePrimeFactors
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreHypersurfaceAvoidance
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Tactic

/-! Simultaneous comparison of local Euler numbers with prescribed special sections. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "V" => Fin 5 → ℂ

private theorem centrePairRange {A : Type*} (v : Fin 2 → A) : Set.range v = {v 0,v 1} := by
  ext a
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem centrePairPowerHomogeneous (J : Ideal A₅)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (v : Fin 2 → A₅) (hv : ∀ j, (v j).IsHomogeneous 1) (n : ℕ) :
    let H := J ⊔ (Ideal.span (Set.range v))^n
    ∀ P ∈ H, ∀ k, homogeneousComponent k P ∈ H := by
  have cut : (Ideal.span (Set.range v)).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) :=
    Ideal.homogeneous_span _ _ (by rintro _ ⟨j,rfl⟩; exact ⟨1,hv j⟩)
  have powers (m : ℕ) : ((Ideal.span (Set.range v))^m).IsHomogeneous (homogeneousSubmodule (Fin 5) ℂ) := by
    induction m with
    | zero => simpa only [pow_zero,Ideal.one_eq_top] using Ideal.IsHomogeneous.top (homogeneousSubmodule (Fin 5) ℂ)
    | succ m ih => rw [pow_succ]; exact ih.mul cut
  exact (graded _).mpr (((graded J).mp hom).sup (powers n))

private theorem pointLengthAntitone {A : Type*} [CommRing A] (Q : PrimeSpectrum A)
    {I J : Ideal A} (le : I ≤ J) : coneLocalQuotientLength J Q ≤ coneLocalQuotientLength I Q := by
  let S := Localization.AtPrime Q.asIdeal
  let f := algebraMap A S
  have incl := Ideal.map_mono (f := f) le
  exact Module.length_le_of_surjective (Submodule.factor incl) (Submodule.factor_surjective incl)

/-- On a given nonempty principal open one can choose a single section
whose local Euler number at every prescribed point is at most that of
each proper special section. The point cones are fixed throughout. -/
theorem fibreCentrePairSpecialization {r : ℕ} {ι : Type*} [Countable ι]
    (J : Ideal A₅) (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (F : Fin 2 → MvPolynomial (Fin r) A₅) (T : Finset V) (special : ι → Fin r → ℂ)
    (d : MvPolynomial (Fin r) ℂ) (nd : d ≠ 0) :
    let v (s : Fin r → ℂ) (j : Fin 2) := eval (algebraMap ℂ A₅ ∘ s) (F j)
    let N (s : Fin r → ℂ) := J ⊔ Ideal.span {v s 0,v s 1}
    let P (z : V) : PrimeSpectrum A₅ := ⟨fibreCentreSurfaceIdeal z,inferInstance⟩
    (∀ s j, (v s j).IsHomogeneous 1) →
    (∀ z ∈ T, z ≠ 0 ∧ ∀ s, N s ≤ (P z).asIdeal) →
    (∀ z ∈ T, ∀ i : ι, (P z).asIdeal ∈ (N (special i)).minimalPrimes) →
    (∀ s, aeval s d ≠ 0 → ∀ z ∈ T, (P z).asIdeal ∈ (N s).minimalPrimes) →
    ∃ s : Fin r → ℂ, aeval s d ≠ 0 ∧ ∀ z ∈ T, ∀ i : ι,
      conePairLocalEuler J (v s 0) (v s 1) (P z) ≤
        conePairLocalEuler J (v (special i) 0) (v (special i) 1) (P z) := by
  classical
  intro v N P homogeneous points specialMin generalMin
  let Z := {z // z ∈ T}
  have live (z : Z) : ∃ j : Fin 5, (z : V) j ≠ 0 := by
    by_contra! dead
    exact (points z z.property).1 (funext dead)
  choose j hj using live
  let u (z : Z) (k : Fin 4) := (z : V) ((j z).succAbove k) / (z : V) (j z)
  let δ (z : Z) := (TauCeti.dehomogenize (R := ℂ) (j z)).toRingHom
  let Q (z : Z) : PrimeSpectrum A₄ := ⟨RingHom.ker (aeval (R := ℂ) (u z)).toRingHom,RingHom.ker_isPrime _⟩
  let G (z : Z) (b : Fin 2) := MvPolynomial.map (δ z) (F b)
  let H (s : Fin r → ℂ) (n : ℕ) := J ⊔ (Ideal.span (Set.range (v s)))^n
  have evalG (z : Z) (s : Fin r → ℂ) (b : Fin 2) :
      eval (algebraMap ℂ A₄ ∘ s) (G z b) = δ z (v s b) := by
    change eval (algebraMap ℂ A₄ ∘ s) (MvPolynomial.map (δ z) (F b)) =
      δ z (eval (algebraMap ℂ A₅ ∘ s) (F b))
    rw [MvPolynomial.eval_map,MvPolynomial.eval₂_comp]
    congr 1
    funext i
    exact ((TauCeti.dehomogenize (R := ℂ) (j z)).commutes (s i)).symm
  have affine (z : Z) (s : Fin r → ℂ) (n : ℕ) :
      (H s n).map (δ z) = J.map (δ z) ⊔
        (Ideal.span (Set.range fun b => eval (algebraMap ℂ A₄ ∘ s) (G z b)))^n := by
    change (J ⊔ (Ideal.span (Set.range (v s)))^n).map (δ z) = _
    simp only [Ideal.map_sup,Ideal.map_pow,Ideal.map_span,←Set.range_comp,evalG]
    rfl
  have normPrime (z : Z) :
      (⟨fibreCentreSurfaceIdeal ((j z).insertNth 1 (u z)),inferInstance⟩ : PrimeSpectrum A₅) = P z :=
    PrimeSpectrum.ext (fibreCentrePointConeNormalize (j z) z (hj z))
  have cmpChart (z : Z) (s : Fin r → ℂ) (n : ℕ) :
      coneLocalQuotientLength (H s n) (P z) =
        coneLocalQuotientLength ((H s n).map (δ z)) (Q z) := by
    have eq := fibreCentrePointChartLength (j z) (u z) (H s n)
      (centrePairPowerHomogeneous J hom (v s) (homogeneous s) n)
    exact (congrArg (coneLocalQuotientLength (H s n)) (normPrime z)).symm.trans eq
  have through (z : Z) (s : Fin r → ℂ) (n : ℕ) :
      (H s (n+1)).map (δ z) ≤ (Q z).asIdeal := by
    have small : H s (n+1) ≤ N s := by
      change J ⊔ (Ideal.span (Set.range (v s)))^(n+1) ≤ _
      rw [centrePairRange]
      exact sup_le_sup_left (Ideal.pow_le_self (Nat.succ_ne_zero n)) J
    have inPrime := small.trans ((points z z.property).2 s)
    rw [←normPrime z] at inPrime
    have pt := (fibreCentreConePointIdeal (H s (n+1))
      (centrePairPowerHomogeneous J hom (v s) (homogeneous s) _) ((j z).insertNth 1 (u z))).mp inPrime
    apply Ideal.map_le_iff_le_comap.mpr
    intro W hW
    change aeval (u z) (TauCeti.dehomogenize (j z) W) = 0
    rw [TauCeti.aeval_dehomogenize]
    exact pt W hW
  have opens (z : Z) (i : ι) (n k : ℕ) :
      ∃ c : MvPolynomial (Fin r) ℂ, aeval (special i) c ≠ 0 ∧
        ∀ s : Fin r → ℂ, aeval s c ≠ 0 →
          coneLocalQuotientLength ((H s (n+1)).map (δ z) ⊔ (Q z).asIdeal^(k+1)) (Q z) ≤
            coneLocalQuotientLength ((H (special i) (n+1)).map (δ z) ⊔ (Q z).asIdeal^(k+1)) (Q z) := by
    simp only [affine]
    exact fibreCentrePointJetRankOpen (u z) (J.map (δ z)) (G z) (special i) (n+1) (k+1) (by omega)
      (fun s => (affine z s (n+1)) ▸ through z s n)
  choose c nc hcmp using opens
  let indices := Option (Z × ι × ℕ × ℕ)
  let condition : indices → MvPolynomial (Fin r) ℂ
    | none => d
    | some (z,i,n,k) => c z i n k
  have nonzero (a : indices) : condition a ≠ 0 := by
    rcases a with _|⟨z,i,n,k⟩
    · exact nd
    · exact fun eq => nc z i n k (by rw [show c z i n k = 0 from eq,map_zero])
  obtain ⟨enumerate,onto⟩ := exists_surjective_nat indices
  let _ : Uncountable ℂ := Set.not_countable_univ_iff.mp not_countable_complex
  obtain ⟨s,safe⟩ := fibreCentreSimultaneousChoice r (condition ∘ enumerate) (fun m => nonzero (enumerate m))
  have good (a : indices) : aeval s (condition a) ≠ 0 := by
    obtain ⟨m,rfl⟩ := onto a
    exact safe m
  refine ⟨s,good none,fun z hz i => ?_⟩
  let w : Z := ⟨z,hz⟩
  obtain ⟨finiteS,limitS⟩ := conePairLocalSamuel J (v s 0) (v s 1) (P z) (generalMin s (good none) z hz)
  obtain ⟨finiteI,limitI⟩ := conePairLocalSamuel J (v (special i) 0) (v (special i) 1) (P z) (specialMin z hz i)
  have cmp (n : ℕ) :
      coneLocalQuotientLength (H s (n+1)) (P z) ≤ coneLocalQuotientLength (H (special i) (n+1)) (P z) := by
    have fin : coneLocalQuotientLength ((H s (n+1)).map (δ w)) (Q w) ≠ ⊤ := by
      rw [←cmpChart]
      simpa only [H,centrePairRange] using finiteS (n+1)
    obtain ⟨k,kp,eq⟩ := fibreCentrePointJetAttainsLength (Q w) ((H s (n+1)).map (δ w)) fin
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kp)
    rw [show P z = P w from rfl,cmpChart,cmpChart,←eq]
    exact (hcmp w i n k s (good (some (w,i,n,k)))).trans (pointLengthAntitone _ le_sup_left)
  have bound : ∀ᶠ n : ℕ in atTop,
      ((coneLocalQuotientLength (J ⊔ (Ideal.span {v s 0,v s 1})^n) (P z)).toNat : ℝ)/(n:ℝ)^2 ≤
        ((coneLocalQuotientLength (J ⊔ (Ideal.span {v (special i) 0,v (special i) 1})^n) (P z)).toNat : ℝ)/(n:ℝ)^2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have inequality := ENat.toNat_le_toNat
      (by simpa only [H,centrePairRange] using cmp n) (finiteI (n+1))
    exact div_le_div_of_nonneg_right (by exact_mod_cast inequality) (sq_nonneg _)
  have ordered := le_of_tendsto_of_tendsto limitS limitI bound
  exact_mod_cast (show (conePairLocalEuler J (v s 0) (v s 1) (P z) : ℝ) ≤
    (conePairLocalEuler J (v (special i) 0) (v (special i) 1) (P z) : ℝ) by linarith)

end
end SquareFreeQuintic
