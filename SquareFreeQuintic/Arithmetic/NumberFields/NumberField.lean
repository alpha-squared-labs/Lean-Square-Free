/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Arithmetic.Basic
public import SquareFreeQuintic.Arithmetic.NumberFields.CofactorDyadic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.UnitEquation.SolutionCount
import TauCeti.RingTheory.Polynomial.ScaleRoots
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.EmbeddingCharts
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

@[expose] public section

namespace SquareFreeQuintic
open Polynomial Filter
open scoped NumberField
noncomputable section

/-- The two archimedean comparisons, with a common constant. -/
def comparable (C x y : ℝ) : Prop := y / C ≤ x ∧ x ≤ C * y

/-- A monic `f` and an integral generator `θ` of `K` with minimal polynomial `f` over `ℚ`. -/
def RootModel (f : IntPoly) {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) : Prop :=
  f.Monic ∧ minpoly ℚ (θ : K) = rationalPolynomial f ∧
    IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤

/-- For a quintic `F` with leading coefficient `a`, the monic model is `a⁴ F(T/a)`. -/
def monicModel (F : IntPoly) : IntPoly :=
  X^5 + ∑ i ∈ Finset.range 5, Polynomial.monomial i (F.coeff i * F.leadingCoeff^(4-i))

/-- A positive-degree irreducible polynomial has a monic integral normalization. -/
theorem monicNormalization (F : IntPoly) (hi : Irreducible (rationalPolynomial F))
    (hd : 0 < F.natDegree) :
    F.integralNormalization.Monic ∧ Irreducible (rationalPolynomial F.integralNormalization) ∧
    ∀ n : ℤ, F.integralNormalization.eval (F.leadingCoeff*n) =
      F.leadingCoeff^(F.natDegree-1) * F.eval n := by
  have hF : F ≠ 0 := fun h => by simp [h] at hd
  have ha : (F.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hF)
  refine ⟨monic_integralNormalization hF, ?_, fun n =>
    integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id ℤ) n⟩
  apply (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))).mp
  have eqn := congrArg (Polynomial.map (Int.castRingHom ℚ))
    F.integralNormalization_mul_C_leadingCoeff
  rw [Polynomial.map_mul, Polynomial.map_C, map_scaleRoots _ _ _ ha] at eqn
  change Irreducible ((F.integralNormalization.map _) * C ((Int.castRingHom ℚ) F.leadingCoeff))
  rw [eqn]
  exact hi.scaleRoots (isUnit_iff_ne_zero.mpr ha)

theorem monicModel_eq_normalization (F : IntPoly) (hd : F.natDegree = 5) : monicModel F = F.integralNormalization := by
  have hne : F ≠ 0 := fun h => by simp [h] at hd
  ext i
  by_cases he : i = 5
  · subst i
    rw [← hd, integralNormalization_coeff_natDegree hne, hd]
    simp [monicModel, coeff_monomial, Finsupp.single_apply]
  · rw [integralNormalization_coeff_ne_natDegree (by omega : i ≠ F.natDegree), hd]
    by_cases hlt : i < 5
    · simp [monicModel, coeff_X_pow, coeff_monomial, Finsupp.single_apply, hlt, he]
    · have hz : F.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [monicModel, coeff_X_pow, coeff_monomial, Finsupp.single_apply, hlt, he, hz]

/-- Choose the sign before rescaling, so positive dyadic inputs stay positive. -/
theorem positiveMonicNormalization (F : IntPoly) (hd : 0 < F.natDegree)
    (hi : Irreducible (rationalPolynomial F)) :
    ∃ A : ℕ, 0 < A ∧ ∃ f : IntPoly, f.Monic ∧ f.natDegree = F.natDegree ∧
      Irreducible (rationalPolynomial f) ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ A → ∀ n : ℕ,
        ((p : ℤ)^2 ∣ F.eval (n : ℤ)) ↔ (p : ℤ)^2 ∣ f.eval ((A : ℤ)*n) := by
  wlog hpos : 0 < F.leadingCoeff generalizing F
  · have hne : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hd)
    obtain ⟨A,hA,f,hf,hdeg,hir,hdiv⟩ := this (-F) (by simpa) (by
      simpa [rationalPolynomial] using (Associated.neg_left (Associated.refl (rationalPolynomial F))).irreducible_iff.mpr hi) (by simp; omega)
    exact ⟨A,hA,f,hf,by simpa using hdeg,hir,fun p hp hpa n => by simpa using hdiv p hp hpa n⟩
  obtain ⟨hm,hir,heval⟩ := monicNormalization F hi hd
  have hcast : (F.leadingCoeff.natAbs : ℤ) = F.leadingCoeff := by
    rw [Int.natCast_natAbs, abs_of_pos hpos]
  refine ⟨F.leadingCoeff.natAbs, Int.natAbs_pos.mpr hpos.ne', F.integralNormalization,
    hm, natDegree_integralNormalization, hir, ?_⟩
  intro p hp hpa n
  have hcop : IsCoprime (p : ℤ) F.leadingCoeff := by
    have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hprime.coprime_iff_not_dvd.mpr (fun h => hpa (Int.natCast_dvd_natCast.mp (hcast ▸ h)))
  rw [hcast, heval]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, (hcop.pow_left.pow_right).dvd_of_dvd_mul_left⟩

theorem monicReduction (F : IntPoly) (hF : IrreducibleQuintic F) :
    (monicModel F).Monic ∧ IrreducibleQuintic (monicModel F) ∧
    ∀ n : ℤ, (monicModel F).eval (F.leadingCoeff*n) = F.leadingCoeff^4 * F.eval n := by
  rw [monicModel_eq_normalization F hF.1]
  obtain ⟨hm,hir,heval⟩ := monicNormalization F hF.2 (by rw [hF.1]; decide)
  exact ⟨hm, ⟨natDegree_integralNormalization.trans hF.1, hir⟩, by simpa [hF.1] using heval⟩

/-- Choose the sign of F before rescaling the positive dyadic interval to (AX, 2AX]. -/
theorem positiveMonicReduction (F : IntPoly) (hF : IrreducibleQuintic F) :
    ∃ A : ℕ, 0 < A ∧ ∃ f : IntPoly, f.Monic ∧ IrreducibleQuintic f ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ A → ∀ n : ℕ,
        ((p : ℤ)^2 ∣ F.eval (n : ℤ)) ↔ (p : ℤ)^2 ∣ f.eval ((A : ℤ)*n) := by
  obtain ⟨A,hA,f,hm,hd,hi,h⟩ := positiveMonicNormalization F (by rw [hF.1]; decide) hF.2
  exact ⟨A,hA,f,hm,⟨hd.trans hF.1,hi⟩,h⟩

/-- The representatives, denominator and comparison constants precede the scale, n and d. -/
def BalancedAt (f : IntPoly) {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (A : ℝ) (degree : ℕ) : Prop :=
    ∃ reps : Finset (Ideal (𝓞 K)), ∃ μ : ℕ, 0 < μ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ n d : ℕ, A * X < n → (n : ℝ) ≤ 2 * A * X →
      0 < d → d.Coprime f.discr.natAbs → (d : ℤ) ^ 2 ∣ f.eval (n : ℤ) →
      ∃ I ∈ reps, I ≠ ⊥ ∧ ∃ α β : 𝓞 K,
        α ^ 2 * β = (μ : 𝓞 K) * ((n : 𝓞 K) - θ) ∧
        (Algebra.norm ℤ α).natAbs = d * Ideal.absNorm I ∧
        ∀ σ : K →ₐ[ℚ] ℂ, comparable C ‖σ (α : K)‖ ((d : ℝ) ^ (1/(degree : ℝ))) ∧
          comparable C ‖σ (β : K)‖ (X * (d : ℝ) ^ (-2/(degree : ℝ)))

theorem rootModel_minpoly {K : Type*} [Field K] [NumberField K] {f : IntPoly} {θ : 𝓞 K}
    (hθ : RootModel f θ) : minpoly ℤ θ = f := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change (minpoly ℤ θ).map (algebraMap ℤ ℚ) = rationalPolynomial f
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral]
  exact hθ.2.1

/-- The ideal of norm `d` cut out by `n - θ`, including composite square
divisors. The single-root form of Dedekind factorization in
`OAI.QuarticPowerFree.root_prime_ideal` supplies a prime of norm `p` and
membership of `n - θ` in its prescribed power. Excluding the discriminant
gives both the simple-root and order-exponent hypotheses. -/
theorem squareDivisorIdeal (f : IntPoly) {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hθ : RootModel f θ) (n : ℤ) (d : ℕ) (hd : 0 < d)
    (hcop : d.Coprime f.discr.natAbs) (hdiv : (d : ℤ)^2 ∣ f.eval n) :
    ∃ I : Ideal (𝓞 K), I.absNorm = d ∧ (n : 𝓞 K) - θ ∈ I^2 := by
  classical
  let t : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨θ,(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (IsAlgebraic.of_finite ℚ _)).mp hθ.2.2⟩
  have hmin := rootModel_minpoly hθ
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    let : Fact p.Prime := ⟨hp⟩
    have hpd : p.Coprime f.discr.natAbs := hcop.coprime_dvd_left (dvd_pow_self p he.ne')
    have hgood : ¬ (p : ℤ) ∣ f.discr := fun h => hp.coprime_iff_not_dvd.mp hpd
      (by simpa using Int.natAbs_dvd_natAbs.mpr h)
    have hindex := t.not_dvd_exponent_of_not_dvd_discr_minpoly (p := p)
      (show ¬ (p : ℤ) ∣ (minpoly ℤ t.val).discr from hmin.symm ▸ hgood)
    have hdv : (p : ℤ)^(e*2) ∣ (minpoly ℤ θ).eval n := by
      simpa only [hmin, Nat.cast_pow, pow_mul] using hdiv
    have hpdiv := (dvd_pow_self (p : ℤ) (by positivity : e*2 ≠ 0)).trans hdv
    have hsep := (Polynomial.Monic.separable_map_zmod_iff_not_dvd_discr hθ.1 p).mpr hgood
    have evalCast (g : IntPoly) : (g.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) =
        ((g.eval n : ℤ) : ZMod p) := by rw [eval_map]; exact (eval₂_at_apply ..)
    have hroot : (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = 0 := by
      rw [evalCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [hmin] using hpdiv
    have hder : ¬ (p : ℤ) ∣ (minpoly ℤ θ).derivative.eval n := by
      rw [hmin, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← evalCast, ← derivative_map]
      exact hsep.eval₂_derivative_ne_zero (RingHom.id _) hroot
    obtain ⟨P,_,_,hN,hmem⟩ := OAI.QuarticPowerFree.root_prime_ideal θ n p (e*2)
      hp (by positivity) hindex hder hdv
    exact ⟨P^e, by rw [map_pow,hN], by rwa [← pow_mul]⟩
  | zero => omega
  | one => exact ⟨1, map_one _, by rw [one_pow,Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | coprime a b ha hb hab ihA ihB =>
    obtain ⟨I,hI,hnI⟩ := ihA (by omega) (Nat.coprime_mul_iff_left.mp hcop).1
      ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right a b)) 2).trans hdiv)
    obtain ⟨J,hJ,hnJ⟩ := ihB (by omega) (Nat.coprime_mul_iff_left.mp hcop).2
      ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left b a)) 2).trans hdiv)
    have hIJ : IsCoprime I J := by
      have hc : IsCoprime (a : 𝓞 K) (b : 𝓞 K) := by
        simpa only [map_natCast] using hab.isCoprime.map (Int.castRingHom (𝓞 K))
      obtain ⟨u,v,huv⟩ := hc
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply (I ⊔ J).eq_top_iff_one.mpr
      rw [← huv]
      exact (I ⊔ J).add_mem (Ideal.mem_sup_left (I.mul_mem_left u (hI ▸ I.absNorm_mem)))
        (Ideal.mem_sup_right (J.mul_mem_left v (hJ ▸ J.absNorm_mem)))
    refine ⟨I*J,by rw [map_mul,hI,hJ],?_⟩
    rw [mul_pow,Ideal.mul_eq_inf_of_isCoprime hIJ.pow_left.pow_right]
    exact ⟨hnI,hnJ⟩

/-- Balanced factorizations for cubic and quintic root models. Use
`OAI.QuarticPowerFree.balanced_ideal_factorization` at power two for the
ideal-class and Dirichlet unit balancing. The bound on `n - θ` in the
fixed dyadic interval supplies the cofactor height. -/
theorem balancedFactorizationDegree (f : IntPoly) (_hd : f.natDegree = 3 ∨ f.natDegree = 5)
    {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : RootModel f θ)
    (A : ℝ) (hA : 1 ≤ A) : BalancedAt f θ A f.natDegree := by
  classical
  let t : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨θ,(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (IsAlgebraic.of_finite ℚ _)).mp hθ.2.2⟩
  have hdeg : Module.finrank ℚ K = f.natDegree :=
    t.natDegree_minpoly.symm.trans (congrArg Polynomial.natDegree (rootModel_minpoly hθ))
  let e := (f.natDegree : ℝ)⁻¹
  have he : 0 ≤ e := by dsimp [e]; positivity
  obtain ⟨μ,S,C,hμ,hC,hS,hfac⟩ := OAI.QuarticPowerFree.balanced_ideal_factorization K 2
  obtain ⟨D,hD,hbalance⟩ := OAI.QuarticPowerFree.absorb_finite_ideal_norms S hS C hC e he
  obtain ⟨R,hR,hdiff⟩ := OAI.QuarticPowerFree.uniform_root_difference_bounds (θ : K)
  let B := max D (max (2*D^2 / ((μ : ℝ)*A)) ((3*D^2)*((μ : ℝ)*A)))
  have hdpos := zero_lt_one.trans_le hD
  have hB : 0 < B := hdpos.trans_le (le_max_left ..)
  have hμR : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hApos := zero_lt_one.trans_le hA
  refine ⟨S,μ,hμ,B,hB,?_⟩
  filter_upwards [eventually_ge_atTop R] with X hRX
  have hX := hR.trans_le hRX
  have hAX := le_mul_of_one_le_left hX.le hA
  intro n d hn hn' hd' hc hdvd
  obtain ⟨I,hI,hmem⟩ := squareDivisorIdeal f θ hθ n d hd' hc hdvd
  have hI0 : I ≠ ⊥ := fun hz => hd'.ne' (hI.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hz))
  obtain ⟨J,hJ,α,_,β,hspan,hfactor,hemb⟩ := hfac I hI0 _ hmem
  refine ⟨J,hJ,hS J hJ,α,β,by simpa only [Int.cast_natCast] using hfactor,?_,?_⟩
  · have hnorm := congrArg Ideal.absNorm hspan
    simpa only [Ideal.absNorm_span_singleton,map_mul,hI] using hnorm
  · intro σ
    let w := NumberField.InfinitePlace.mk σ.toRingHom
    have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd'
    have ha := hemb w
    rw [hI,hdeg] at ha
    obtain ⟨hal,hau⟩ := hbalance d hd' J hJ _ ha.1 ha.2
    have hdiff' := hdiff (A*X) (hRX.trans hAX) n (by exact_mod_cast hn) (by push_cast; linarith) w
    have hfK : (α : K)^2 * (β : K) = (μ : K)*((n : K)-(θ : K)) := by exact_mod_cast hfactor
    have hb := OAI.QuarticPowerFree.companion_archimedean_bounds w (α : K) (β : K) (θ : K)
      n μ 2 hμ (by simpa only [Int.cast_natCast] using hfK) d (A*X) D e hp (hX.le.trans hAX) hdpos hal hau hdiff'.1 hdiff'.2
    have hpow : (d : ℝ)^(-2/(f.natDegree : ℝ)) = ((d : ℝ)^(e*(2:ℕ)))⁻¹ := by
      rw [← Real.rpow_neg hp.le]
      congr 1
      dsimp [e]; ring
    rw [map_div₀,NumberField.InfinitePlace.map_natCast] at hb
    have hmono : D ≤ B := le_max_left .. 
    have hpowpos : 0 ≤ (d : ℝ)^e := (Real.rpow_pos_of_pos hp _).le
    have ht : 0 ≤ X * (d : ℝ)^(-2/(f.natDegree : ℝ)) := by positivity
    refine ⟨?_,?_⟩
    · change (d : ℝ)^(1/(f.natDegree : ℝ))/B ≤ w (α : K) ∧ w (α : K) ≤ B*(d : ℝ)^(1/(f.natDegree : ℝ))
      simp only [one_div]
      exact ⟨(div_le_div_of_nonneg_left hpowpos hdpos hmono).trans (by simpa [div_eq_inv_mul] using hal),
        hau.trans (mul_le_mul_of_nonneg_right hmono hpowpos)⟩
    · let Y := X * (d : ℝ)^(-2/(f.natDegree : ℝ))
      have hY : 0 ≤ Y := ht
      have low : (2*D^2/((μ:ℝ)*A))⁻¹ * Y ≤ w (β : K) := by
        have h := (le_div_iff₀ hμR).mp hb.1
        convert h using 1
        dsimp [Y]; rw [hpow]; push_cast; field_simp
      have upp : w (β : K) ≤ (3*D^2*((μ:ℝ)*A))*Y := by
        have h := (div_le_iff₀ hμR).mp hb.2
        convert h using 1
        dsimp [Y]; rw [hpow]; push_cast; ring
      have hl : 2*D^2/((μ:ℝ)*A) ≤ B := (le_max_left ..).trans (le_max_right ..)
      have hu : 3*D^2*((μ:ℝ)*A) ≤ B := (le_max_right ..).trans (le_max_right ..)
      change Y/B ≤ w (β : K) ∧ w (β : K) ≤ B*Y
      exact ⟨(div_le_div_of_nonneg_left hY (by positivity) hl).trans (by simpa only [div_eq_inv_mul] using low),
        upp.trans (mul_le_mul_of_nonneg_right hu ht)⟩

/-- Balanced factorization for an irreducible quintic uses exponent denominator five. -/
theorem balancedFactorization (f : IntPoly) (hf : IrreducibleQuintic f)
    {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : RootModel f θ)
    (A : ℝ) (hA : 1 ≤ A) : BalancedAt f θ A 5 :=
  hf.1 ▸ balancedFactorizationDegree f (Or.inr hf.1) θ hθ A hA

/-- The zero-perturbation specialization of the Evertse–Schlickewei–Schmidt
subspace-cover bound over `AlgebraicClosure ℚ`. The hypothesis covers
nondegenerate group elements whose coordinates sum to one. -/
def EssSubspaceCover : Prop := TauCeti.IsUnitEquationCoverBound (AlgebraicClosure ℚ)
    (fun m s => ⌊Real.exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊)

/-- The binary, unit-coefficient solution count follows from the explicit
subspace cover over the algebraic numbers. This is the binary specialization
of TauCeti's conditional Evertse–Schlickewei–Schmidt bound. -/
theorem binarySolutionsOfCover {K : Type*} [Field K] [CharZero K]
    (cover : EssSubspaceCover)
    (Γ : Subgroup (Fin 2 → Kˣ)) {r : ℕ} (hr : Module.rank ℤ (Additive Γ) ≤ r) :
    {x | x ∈ Γ ∧ TauCeti.IsNondegenerateSolution (fun _ : Fin 2 => (1 : K))
      (fun i => (x i : K))}.encard ≤ ⌊Real.exp ((12 : ℝ)^6 * (r + 1))⌋₊ := by
  have h := TauCeti.encard_isNondegenerateSolution_le_floor_exp_of_subspaceCover_of_isAlgClosed
    ℚ cover Γ hr (fun _ => (1 : K))
  norm_num [Fintype.card_fin] at h ⊢
  exact h

/-- Rank-nullity for the coordinate projection gives the factor of two even
when the group has torsion or is not finitely generated. -/
theorem binaryGroupRank {K : Type} [Field K] (G : Subgroup Kˣ) {r : ℕ}
    (hr : Module.rank ℤ (Additive G) ≤ r) :
    Module.rank ℤ (Additive (Subgroup.pi (Set.univ : Set (Fin 2)) (fun _ => G))) ≤ (↑(2*r) : Cardinal) := by
  let Γ := Subgroup.pi (Set.univ : Set (Fin 2)) (fun _ => G)
  let coord (i : Fin 2) : Γ →* G :=
    { toFun := fun x => ⟨x.val i,x.property i (Set.mem_univ _)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let f := (coord 0).toAdditive.toIntLinearMap
  let g := (coord 1).toAdditive.toIntLinearMap.comp f.ker.subtype
  have hinj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply (Additive.toMul.injective)
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg (fun z : Additive G => z.toMul.val) (x.property.trans y.property.symm)
    · exact congrArg (fun z : Additive G => z.toMul.val) h
  change Module.rank ℤ (Additive Γ) ≤ _
  rw [← f.rank_range_add_rank_ker, Nat.cast_mul, Nat.cast_ofNat, two_mul]
  exact add_le_add ((Submodule.rank_le _).trans hr) ((LinearMap.rank_le_of_injective g hinj).trans hr)

/-- Converts the uniform ESS subspace cover into a bound for pairs (u,v) in G². -/
theorem unitEquationBound_of_cover
    (cover : EssSubspaceCover) (r : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [CharZero K]
    (G : Subgroup Kˣ), Module.rank ℤ (Additive G) ≤ r →
    let sols := {u : Kˣ × Kˣ | u.1 ∈ G ∧ u.2 ∈ G ∧ (u.1 : K) + (u.2 : K) = 1}
    sols.Finite ∧ sols.ncard ≤ B := by
  refine ⟨⌊Real.exp ((12:ℝ)^6 * ((2*r : ℕ) + 1))⌋₊,?_⟩
  intro K _ _ G hr sols
  let Γ := Subgroup.pi (Set.univ : Set (Fin 2)) (fun _ => G)
  have h := binarySolutionsOfCover cover Γ (binaryGroupRank G hr)
  let e := (finTwoArrowEquiv Kˣ).symm
  have hm : sols.MapsTo e {x | x ∈ Γ ∧ TauCeti.IsNondegenerateSolution (fun _ : Fin 2 => (1 : K))
      (fun i => (x i : K))} := by
    rintro ⟨a,b⟩ ⟨ha,hb,hab⟩
    refine ⟨fun i _ => ?_, TauCeti.isNondegenerateSolution_fin_two_iff.mpr ?_⟩
    · fin_cases i <;> assumption
    · simpa [e, finTwoArrowEquiv] using And.intro hab (And.intro a.ne_zero b.ne_zero)
  have hcount := (Set.encard_le_encard_of_injOn hm e.injective.injOn).trans h
  have hfinite := Set.finite_of_encard_le_coe hcount
  refine ⟨hfinite,?_⟩
  rwa [← Nat.cast_le (α := ℕ∞),hfinite.cast_ncard_eq]

/-- The archimedean rank and number of allowed finite places give a
uniform rank bound as the field and prime support vary with β. -/
theorem sUnitRankBound (L : Type*) [Field L] [NumberField L]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L))) [Finite S] {u s : ℕ}
    (hu : NumberField.Units.rank L ≤ u) (hs : Nat.card S ≤ s) :
    Module.rank ℤ (Additive (S.unit L)) ≤ (↑(u+s) : Cardinal) := by
  classical
  let := Fintype.ofFinite S
  let f : Additive (S.unit L) →ₗ[ℤ] (S → ℤ) := LinearMap.pi fun v =>
    (v.val.valuationOfNeZero.comp (S.unit L).subtype).toAdditive.toIntLinearMap
  let E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L)) := ∅
  -- A kernel element has valuation one at every finite place.
  let g : f.ker →+ Additive (E.unit L) :=
    { toFun := fun x => .ofMul ⟨x.val.toMul.val, fun v _ => by
        by_cases hv : v ∈ S
        · have hx := congrFun (LinearMap.mem_ker.mp x.property) ⟨v,hv⟩
          have hval : v.valuationOfNeZero x.val.toMul.val = 1 :=
            Multiplicative.toAdd.injective hx
          simpa using v.valuationOfNeZero_eq_iff.mp hval
        · exact x.val.toMul.property v hv⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg Additive.ofMul (Subtype.ext (congrArg (fun x : Additive (E.unit L) => x.toMul.val) h)))
  let e : E.unit L ≃* (𝓞 L)ˣ := (Set.unitEquivUnitsInteger E L).trans
    (Units.mapEquiv (IsDedekindDomain.integerEmptyEquiv (𝓞 L) L).toMulEquiv)
  have hker : Module.rank ℤ f.ker ≤ (u : Cardinal) := calc
    _ ≤ Module.rank ℤ (Additive (E.unit L)) := LinearMap.rank_le_of_injective g.toIntLinearMap hinj
    _ = Module.rank ℤ (Additive (𝓞 L)ˣ) := e.toAdditive.toIntLinearEquiv.rank_eq
    _ = (NumberField.Units.rank L : Cardinal) := by rw [← NumberField.Units.finrank_eq, Module.finrank_eq_rank]
    _ ≤ _ := by exact_mod_cast hu
  have hrange : Module.rank ℤ f.range ≤ (s : Cardinal) := calc
    _ ≤ Module.rank ℤ (S → ℤ) := Submodule.rank_le _
    _ = (Nat.card S : Cardinal) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by exact_mod_cast hs
  rw [← f.rank_range_add_rank_ker, Nat.cast_add, add_comm (u : Cardinal)]
  exact add_le_add hrange hker

open NumberField IsDedekindDomain in
/-- The group containing all integral divisors of a fixed positive integer has
bounded rank, uniformly over fields of bounded degree. Count prime ideals above
m by injecting their reductions into subsets of the finite ring O_K/(m). -/
theorem cofactorDivisorGroup (m d : ℕ) (hm : 0 < m) (K : Type) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K ≤ d) :
    ∃ G : Subgroup Kˣ, Module.rank ℤ (Additive G) ≤ (↑(d+2^(m^d)) : Cardinal) ∧
      ∀ x : 𝓞 K, x ∣ (m : 𝓞 K) → ∃ u : Kˣ, u ∈ G ∧ (u : K) = (x : K) := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | (m : 𝓞 K) ∈ v.asIdeal}
  have hc : Nat.card ((𝓞 K) ⧸ I) = m ^ Module.finrank ℚ K := by
    rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hm.ne')
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let φ := Ideal.Quotient.mk I
  let encode (v : S) : Set ((𝓞 K) ⧸ I) := ↑(v.val.asIdeal.map φ)
  have pull (v : S) : (v.val.asIdeal.map φ).comap φ = v.val.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left]
    exact (Ideal.span_singleton_le_iff_mem _).mpr v.property
  have inj : Function.Injective encode := by
    intro v w h
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    rw [← pull v, ← pull w, SetLike.coe_injective h]
  have : Finite S := Finite.of_injective encode inj
  have hs : Nat.card S ≤ 2^(m^d) := by
    apply (Nat.card_le_card_of_injective _ inj).trans
    rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, hc]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hm hd)
  have hr : Units.rank K ≤ d := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    have he := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  refine ⟨S.unit K,sUnitRankBound K S hr hs,?_⟩
  intro x hx
  have hx0 : x ≠ 0 := fun eqn => (Nat.cast_ne_zero.mpr hm.ne') (zero_dvd_iff.mp (eqn ▸ hx))
  have hK : (x : K) ≠ 0 := Subtype.coe_injective.ne hx0
  let u := Units.mk0 (x : K) hK
  refine ⟨u,fun v hv => ?_,rfl⟩
  apply (v.valuation_eq_one_iff_notMem (K := K)).mpr
  exact fun hxv => hv (v.asIdeal.mem_of_dvd hx hxv)


/-- A splitting field in characteristic zero has degree at most the factorial
of the polynomial degree, including polynomials with repeated roots. -/
theorem cofactorSplittingDegree {L : Type} [Field L] [CharZero L] (p : L[X]) :
    Module.finrank L p.SplittingField ≤ p.natDegree.factorial := by
  classical
  let E := p.SplittingField
  have : IsGalois L E := { }
  have : Fact ((p.map (algebraMap L E)).Splits) := ⟨SplittingField.splits _⟩
  rw [← IsGalois.card_aut_eq_finrank L E]
  have h := Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p E)
  change Nat.card p.Gal ≤ _
  apply h.trans
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm]
  apply Nat.factorial_le
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using p.ncard_rootSet_le E

/-- Choose three embeddings of the root field into one fixed splitting field.
Their values on the primitive generator are distinct. -/
theorem cofactorThreeEmbeddings (f : IntPoly) (hd : 3 ≤ f.natDegree)
    {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : RootModel f θ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (σ : Fin 3 → K →ₐ[ℚ] L),
      Function.Injective (fun i => σ i (θ : K)) := by
  classical
  let p := rationalPolynomial f
  let L := p.SplittingField
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let hint := IsIntegral.of_finite ℚ (θ : K)
  let pb := PowerBasis.ofAdjoinSimpleEqTop hint hθ.2.2
  have hg : pb.gen = (θ : K) := PowerBasis.ofAdjoinSimpleEqTop_gen ..
  let R := (minpoly ℚ pb.gen).rootSet L
  have hp : minpoly ℚ pb.gen = p := hg ▸ hθ.2.1
  have hc : Fintype.card R = f.natDegree := by
    change Fintype.card ((minpoly ℚ pb.gen).rootSet L) = _
    rw [hp, Polynomial.card_rootSet_eq_natDegree _ (SplittingField.splits p)]
    · exact Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective h) f
    · rw [← hp]; exact (minpoly.irreducible (IsIntegral.of_finite ℚ pb.gen)).separable
  let ι : Fin 3 ↪ R := (Fin.castLEEmb (hd.trans_eq hc.symm)).trans (Fintype.equivFin R).symm.toEmbedding
  let σ (i : Fin 3) : K →ₐ[ℚ] L := pb.lift (ι i : L) (Polynomial.aeval_eq_zero_of_mem_rootSet (ι i).property)
  refine ⟨L,inferInstance,inferInstance,σ,?_⟩
  intro i j hij
  apply ι.injective
  apply Subtype.ext
  have image (i : Fin 3) : σ i (θ : K) = (ι i : L) := by
    rw [← hg]
    exact pb.lift_gen ..
  rwa [← image i, ← image j]

/-- A common splitting field of the product of three
quadratics contains all three required square roots. -/
theorem cofactorRadicalField (L : Type) [Field L] [NumberField L] (b : Fin 3 → 𝓞 L) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : L →+* E) (t : Fin 3 → 𝓞 E),
      Module.finrank ℚ E ≤ Module.finrank ℚ L * 720 ∧
      ∀ j, (t j : E)^2 = i (b j : L) := by
  classical
  let q (j : Fin 3) : L[X] := X^2 - C (b j : L)
  have hq (j) : (q j).Monic := monic_X_pow_sub_C _ (by decide)
  let p := ∏ j, q j
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => hq j)
  let E := p.SplittingField
  let _ : NumberField E := NumberField.of_module_finite L E
  let i := algebraMap L E
  have deg (j) : (q j).natDegree = 2 := natDegree_X_pow_sub_C ..
  have hpd : p.natDegree = 6 := by
    rw [show p = _ from rfl, Polynomial.natDegree_prod _ _ (fun j _ => (hq j).ne_zero)]
    simp [deg]
  have roots (j : Fin 3) : ∃ t : 𝓞 E, (t : E)^2 = i (b j : L) := by
    have hdiv : (q j).map i ∣ p.map i :=
      (Polynomial.mapRingHom i).map_dvd (Finset.dvd_prod_of_mem q (Finset.mem_univ j))
    have hs : ((q j).map i).Splits := (SplittingField.splits p).of_dvd ((hp.map _).ne_zero) hdiv
    have hpos : 0 < ((q j).map i).natDegree := by rw [natDegree_map,deg]; decide
    obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp hpos).ne'
    have hx' : x^2 = i (b j : L) := by simpa [q,sub_eq_zero] using hx
    have hb : IsIntegral ℤ (i (b j : L)) := map_isIntegral_int i (b j).isIntegral_coe
    exact ⟨⟨x,IsIntegral.of_pow (by decide : 0 < 2) (hx' ▸ hb)⟩,hx'⟩
  choose t ht using roots
  refine ⟨E,inferInstance,inferInstance,i,t,?_,ht⟩
  have hbound := cofactorSplittingDegree p
  rw [hpd] at hbound
  rw [← Module.finrank_mul_finrank ℚ L E]
  exact Nat.mul_le_mul_left _ hbound

/-- Choose the first of the three roots as reference. -/
def cofactorInputFromRatio {L : Type*} [Field L] (μ θ₁ θ₂ θ₃ u : L) : L :=
  let A := μ*(θ₃-θ₁)
  let B := μ*(θ₂-θ₁)
  let t := (B-u*A)/(u*(1-u))
  θ₁ + (t+A)^2/(4*μ*t)

/-- Recover the input from u alone. The square equations and distinct roots
give all nonvanishing conditions, including the denominator t = (z₁−z₃)². -/
theorem cofactorRatioRecovers {L : Type*} [Field L] [CharZero L]
    (μ n θ₁ θ₂ θ₃ z₁ z₂ z₃ : L) (hμ : μ ≠ 0)
    (h₁₂ : θ₁ ≠ θ₂) (h₁₃ : θ₁ ≠ θ₃) (h₂₃ : θ₂ ≠ θ₃)
    (h₁ : z₁^2 = μ*(n-θ₁)) (h₂ : z₂^2 = μ*(n-θ₂)) (h₃ : z₃^2 = μ*(n-θ₃)) :
    let u := (z₁-z₂)/(z₁-z₃)
    u ≠ 0 ∧ 1-u ≠ 0 ∧ cofactorInputFromRatio μ θ₁ θ₂ θ₃ u = n := by
  dsimp only
  have diff {a b t t' : L} (ha : a^2 = μ*(n-t)) (hb : b^2 = μ*(n-t'))
      (ht : t ≠ t') : a-b ≠ 0 := by
    rintro hab
    have h := ha.symm.trans ((sub_eq_zero.mp hab) ▸ hb)
    exact ht (sub_right_inj.mp (mul_left_cancel₀ hμ h))
  have hd := diff h₁ h₃ h₁₃
  have he := diff h₁ h₂ h₁₂
  have hde := diff h₂ h₃ h₂₃
  let D := z₁-z₃
  let u := (z₁-z₂)/D
  have hu : u ≠ 0 := div_ne_zero he hd
  have huD : u*D = z₁-z₂ := div_mul_cancel₀ _ hd
  have h1u : 1-u ≠ 0 := by
    intro hz
    rw [← sub_eq_zero.mp hz] at huD
    change (1:L)*(z₁-z₃) = z₁-z₂ at huD
    apply hde; linear_combination huD
  refine ⟨hu,h1u,?_⟩
  let A := μ*(θ₃-θ₁)
  let B := μ*(θ₂-θ₁)
  have hA : 2*z₁*D = D^2+A := by dsimp [D,A]; linear_combination h₁-h₃
  have hB : 2*z₁*(u*D) = (u*D)^2+B := by rw [huD]; dsimp [B]; linear_combination h₁-h₂
  have ht : (B-u*A)/(u*(1-u)) = D^2 := by
    apply (div_eq_iff (mul_ne_zero hu h1u)).mpr
    linear_combination u*hA - hB
  change θ₁ + (((B-u*A)/(u*(1-u)))+A)^2/(4*μ*((B-u*A)/(u*(1-u)))) = n
  rw [ht, ← hA, ← eq_sub_iff_add_eq']
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hμ) (pow_ne_zero _ hd))).mpr
  linear_combination 4*D^2*h₁

/-- The counting step also works when the chosen radicals or their signs vary
with the input, provided the three differences live in the same group for the fixed β. -/
theorem cofactorCountOfUnitSolutions {L : Type} [Field L] [CharZero L]
    (G : Subgroup Lˣ) (μ θ₁ θ₂ θ₃ : L) (hμ : μ ≠ 0)
    (h₁₂ : θ₁ ≠ θ₂) (h₁₃ : θ₁ ≠ θ₃) (h₂₃ : θ₂ ≠ θ₃)
    (inputs : Set ℤ) (size : ℕ)
    (hsol : let sols := {s : Lˣ × Lˣ | s.1 ∈ G ∧ s.2 ∈ G ∧ (s.1 : L)+(s.2 : L)=1}
            sols.Finite ∧ sols.ncard ≤ size)
    (hz : ∀ n ∈ inputs, ∃ z₁ z₂ z₃ : L,
      z₁^2 = μ*((n:L)-θ₁) ∧ z₂^2 = μ*((n:L)-θ₂) ∧ z₃^2 = μ*((n:L)-θ₃) ∧
      ∃ d₁₂ d₁₃ d₂₃ : Lˣ, d₁₂ ∈ G ∧ d₁₃ ∈ G ∧ d₂₃ ∈ G ∧
        (d₁₂ : L) = z₁-z₂ ∧ (d₁₃ : L) = z₁-z₃ ∧ (d₂₃ : L) = z₂-z₃) :
    inputs.Finite ∧ inputs.ncard ≤ size := by
  classical
  let sols := {s : Lˣ × Lˣ | s.1 ∈ G ∧ s.2 ∈ G ∧ (s.1 : L)+(s.2 : L) = 1}
  let recover (s : Lˣ × Lˣ) := cofactorInputFromRatio μ θ₁ θ₂ θ₃ (s.1 : L)
  have sub : (Int.cast '' inputs : Set L) ⊆ recover '' sols := by
    rintro _ ⟨n,hn,rfl⟩
    obtain ⟨z₁,z₂,z₃,h₁,h₂,h₃,a,b,c,ha,hb,hc,ea,eb,ec⟩ := hz n hn
    refine ⟨(a/b,c/b), ⟨G.div_mem ha hb,G.div_mem hc hb,?_⟩,?_⟩
    · change ((a/b : Lˣ) : L) + ((c/b : Lˣ) : L) = 1
      rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val, ← add_div, div_eq_iff b.ne_zero, one_mul, ea,eb,ec]
      ring
    · change cofactorInputFromRatio μ θ₁ θ₂ θ₃ ((a/b : Lˣ) : L) = n
      rw [Units.val_div_eq_div_val,ea,eb]
      exact (cofactorRatioRecovers μ n θ₁ θ₂ θ₃ z₁ z₂ z₃ hμ h₁₂ h₁₃ h₂₃ h₁ h₂ h₃).2.2
  have hf := hsol.1.image recover
  refine ⟨Set.Finite.of_finite_image (hf.subset sub) Int.cast_injective.injOn,?_⟩
  calc
    inputs.ncard = (Int.cast '' inputs : Set L).ncard := (Set.ncard_image_of_injective inputs Int.cast_injective).symm
    _ ≤ _ := Set.ncard_le_ncard sub hf
    _ ≤ sols.ncard := Set.ncard_image_le hsol.1
    _ ≤ _ := hsol.2

/-- The all-integer cofactor bound is conditional on `EssSubspaceCover`.
On a dyadic interval the unconditional bound is `fixedCofactorDyadic`. -/
theorem fixedCofactorOfCover
    (cover : EssSubspaceCover) (f : IntPoly) (hd : 3 ≤ f.natDegree)
    {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : RootModel f θ)
    (μ : ℕ) (hμ : 0 < μ) :
    ∃ B : ℕ, ∀ β : 𝓞 K, β ≠ 0 →
      let ns := {n : ℤ | ∃ α : 𝓞 K, α ^ 2 * β = (μ : 𝓞 K) * ((n : 𝓞 K) - θ)}
      ns.Finite ∧ ns.ncard ≤ B := by
  classical
  obtain ⟨L,_,_,σ,hσ⟩ := cofactorThreeEmbeddings f hd θ hθ
  let ι (j : Fin 3) := NumberField.RingOfIntegers.mapRingHom (σ j).toRingHom
  let roots (j : Fin 3) : 𝓞 L := ι j θ
  let diff (j k : Fin 3) : 𝓞 L := μ*(roots k-roots j)
  let N (j k : Fin 3) := (Ideal.span {diff j k}).absNorm
  have distinct {j k : Fin 3} (h : j ≠ k) : roots j ≠ roots k :=
    fun e => h (hσ (congrArg (fun x : 𝓞 L => (x : L)) e))
  have normPos {j k : Fin 3} (h : j ≠ k) : 0 < N j k := by
    apply Nat.pos_of_ne_zero
    change (Ideal.span {diff j k}).absNorm ≠ 0
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hμ.ne') (sub_ne_zero.mpr (distinct h.symm))
  have divides (j k : Fin 3) : diff j k ∣ (N j k : 𝓞 L) :=
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  let m := N 0 1 * N 0 2 * N 1 2
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (normPos (by decide)) (normPos (by decide))) (normPos (by decide))
  let d := Module.finrank ℚ L * 720
  obtain ⟨B,hB⟩ := unitEquationBound_of_cover cover (d+2^(m^d))
  refine ⟨B,?_⟩
  intro β _ ns
  obtain ⟨E,_,_,i,t,hdE,ht⟩ := cofactorRadicalField L (fun j => ι j β)
  let φ := NumberField.RingOfIntegers.mapRingHom i
  let θ' (j : Fin 3) : E := i (roots j : L)
  have hdist {j k : Fin 3} (h : j ≠ k) : θ' j ≠ θ' k :=
    i.injective.ne (Subtype.coe_injective.ne (distinct h))
  obtain ⟨G,hG,hdiv⟩ := cofactorDivisorGroup m d hm E hdE
  apply cofactorCountOfUnitSolutions G (μ:E) (θ' 0) (θ' 1) (θ' 2)
    (Nat.cast_ne_zero.mpr hμ.ne') (hdist (by decide)) (hdist (by decide)) (hdist (by decide)) ns B (hB E G hG)
  rintro n ⟨α,hα⟩
  let z (j : Fin 3) : 𝓞 E := φ (ι j α) * t j
  have eqn (j : Fin 3) : (z j : E)^2 = (μ:E)*((n:E)-θ' j) := by
    have hαK : (α : K)^2 * (β : K) = (μ : K)*((n : K) - (θ : K)) := by
      simpa only [map_pow, map_mul, map_sub, map_natCast, map_intCast] using
        congrArg (algebraMap (𝓞 K) K) hα
    have e := congrArg (fun v : K => i (σ j v)) hαK
    change (i (σ j (α : K))* (t j : E))^2 = _
    rw [mul_pow, ht]
    change i (σ j (α : K))^2 * i (σ j (β : K)) = (μ : E) * ((n : E)-i (σ j (θ : K)))
    simpa only [map_mul,map_pow,map_sub,map_natCast,map_intCast] using e
  have unit {j k : Fin 3} (h : N j k ∣ m) :
      ∃ u : Eˣ, u ∈ G ∧ (u:E) = (z j : E) - (z k : E) := by
    have e : (z j - z k)*(z j + z k) = φ (diff j k) := by
      apply Subtype.ext
      change ((z j:E)-(z k:E))*((z j:E)+(z k:E)) = i ((μ:L)*((roots k:L)-(roots j:L)))
      rw [map_mul,map_natCast,map_sub]
      change _ = (μ:E)*(θ' k-θ' j)
      linear_combination eqn j - eqn k
    have h₁ : z j-z k ∣ φ (diff j k) := ⟨_,e.symm⟩
    have h₂ := φ.map_dvd (divides j k)
    change φ (diff j k) ∣ φ (N j k : 𝓞 L) at h₂
    rw [map_natCast] at h₂
    exact hdiv _ (h₁.trans (h₂.trans ((Nat.castRingHom (𝓞 E)).map_dvd h)))
  obtain ⟨u,hu,eu⟩ := unit (j := 0) (k := 1) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨v,hv,ev⟩ := unit (j := 0) (k := 2) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨w,hw,ew⟩ := unit (j := 1) (k := 2) (dvd_mul_left ..)
  exact ⟨_,_,_,eqn 0,eqn 1,eqn 2,u,v,w,hu,hv,hw,eu,ev,ew⟩

/-- One bound for all nonzero cofactors and intervals `T < n ≤ 2*T`.
The proof uses two conjugates and the integer norm in a fixed field. -/
theorem fixedCofactorDyadic (f : IntPoly) (hd : 3 ≤ f.natDegree)
    {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (hθ : RootModel f θ)
    (μ : ℕ) (hμ : 0 < μ) :
    ∃ B : ℕ, ∀ (β : 𝓞 K) (T : ℝ), β ≠ 0 →
      let ns := {n : ℕ | T < (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧
        ∃ α : 𝓞 K, α ^ 2 * β = (μ : 𝓞 K) * ((n : 𝓞 K) - θ)}
      ns.Finite ∧ ns.ncard ≤ B := by
  obtain ⟨L, _, _, σ, hσ⟩ := cofactorThreeEmbeddings f hd θ hθ
  exact fixedCofactorDyadicOfEmbeddings (σ 0).toRingHom (σ 1).toRingHom θ
    (hσ.ne (by decide : (0 : Fin 3) ≠ 1)) μ hμ

/-- The archimedean cofactor box, expressed in an integral basis. -/
theorem boundedCofactorBox (K : Type*) [Field K] [NumberField K] (d : ℕ)
    (hd : Module.finrank ℚ K = d) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ H : ℝ, 0 ≤ H → ∃ S : Finset (𝓞 K),
      (S.card : ℝ) ≤ (2*E*H+1)^d ∧ ∀ β : 𝓞 K,
        (∀ σ : K →ₐ[ℚ] ℂ, ‖σ (β : K)‖ ≤ H) → β ∈ S := by
  classical
  let T := OAI.QuarticPowerFree.integralEmbeddingChart K d hd
  obtain ⟨E,hE,hbound⟩ := T.coordinates_bound
  refine ⟨E,hE,?_⟩
  intro H hH
  let R := ⌊E*H⌋₊
  let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let decode (v : Fin d → I) : 𝓞 K := ∑ i, (v i).val • T.B i
  refine ⟨Finset.univ.image decode, ?_,?_⟩
  · have hcard : Fintype.card (Fin d → I) = (2*R+1)^d := by
      simp [I,Int.card_Icc]; congr 1; omega
    have hh := (Finset.card_image_le (s := Finset.univ) (f := decode)).trans_eq (Finset.card_univ.trans hcard)
    have hr : (R : ℝ) ≤ E*H := Nat.floor_le (mul_nonneg (zero_le_one.trans hE) hH)
    calc
      _ ≤ ((2:ℝ)*R+1)^d := by exact_mod_cast hh
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  · intro β hβ
    have hb := hbound β H hH (fun i => hβ (RingHom.equivRatAlgHom K ℂ (T.σ i)))
    have hi (i : Fin d) : T.coord β i ∈ I := by
      have hR : (T.coord β i).natAbs ≤ R := Nat.le_floor (by
        simpa only [Nat.cast_natAbs,Int.cast_abs] using hb i)
      exact Finset.mem_Icc.mpr (abs_le.mp (by simpa only [← Int.natCast_natAbs] using
        (show ((T.coord β i).natAbs : ℤ) ≤ R by exact_mod_cast hR)))
    refine Finset.mem_image.mpr ⟨fun i => ⟨T.coord β i,hi i⟩,Finset.mem_univ _,?_⟩
    exact T.B.sum_repr β

/-- For `F` irreducible over `ℚ` with degree at least two, each `n ≤ 2*X` has at most
`F.natDegree + 1` prime divisors `p ≥ X` of `F(n)` for all sufficiently large `X`. -/
theorem primeDivisorsPerInput (F : IntPoly) (hi : Irreducible (rationalPolynomial F))
    (hd : 2 ≤ F.natDegree) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ 2*X →
      (((F.eval (n : ℤ)).natAbs.primeFactors.filter fun p : ℕ => X ≤ (p : ℝ)).card) ≤ F.natDegree + 1 := by
  obtain ⟨C,hC,hbound⟩ := OAI.QuarticPowerFree.polynomial_dyadic_eval_bound F
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (1 : ℝ)] with X hCX hX
  intro n hn
  let a := F.eval (n : ℤ)
  let primes := a.natAbs.primeFactors.filter fun p : ℕ => X ≤ (p : ℝ)
  have ha : a ≠ 0 := OAI.QuarticPowerFree.rational_irreducible_eval_ne_zero F hi hd n
  have hh := OAI.QuarticPowerFree.card_large_prime_divisors_le a ha primes
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p hp => Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
    X 1 ((F.natDegree+1 : ℕ) : ℝ) hX zero_lt_one
    (fun p hp => by simpa only [Real.rpow_one] using (Finset.mem_filter.mp hp).2) (by
      rw [Real.rpow_natCast, pow_succ, mul_comm]
      apply (hbound X hX.le n (Int.natCast_nonneg _) (by exact_mod_cast hn)).trans
      rw [Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right hCX (by positivity))
  exact_mod_cast (by simpa only [div_one] using hh : (primes.card : ℝ) ≤ (F.natDegree+1 : ℕ))

/-- For irreducible degree d equal to 3 or 5, the pair tail for P ≥ X is O(1+X^d/P²). -/
theorem cofactorPairTail (F : IntPoly) (d : ℕ) (hd : d = 3 ∨ d = 5) (hdeg : F.natDegree = d)
    (hir : Irreducible (rationalPolynomial F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      let pairs := divisionPairs F X (fun p => P ≤ (p : ℝ))
      pairs.Finite ∧ (pairs.ncard : ℝ) ≤ C*(1+X^d/P^2) := by
  classical
  have hdp : 0 < d := by rcases hd with h|h <;> omega
  obtain ⟨a,ha,f,hm,hfd,hif,heval⟩ := positiveMonicNormalization F (by omega) hir
  let M := OAI.QuarticPowerFree.arithmeticModel f hif (by omega)
  let θ := M.integralRoot
  have hθ : RootModel f θ := by
    have hr : (θ : M.Carrier) = M.root := by simpa [θ,hm.leadingCoeff] using M.integralRoot_eq
    refine ⟨hm,?_,?_⟩
    · apply Eq.symm
      apply minpoly.eq_of_irreducible_of_monic hif _ (hm.map _)
      rw [hr]
      change (f.map (algebraMap ℤ ℚ)).aeval M.root = 0
      rw [aeval_map_algebraMap]
      exact M.root_eq
    · apply (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (IsAlgebraic.of_finite ℚ _)).mpr
      rw [← M.powerBasis_gen]
      exact M.powerBasis.adjoin_gen_eq_top
  have hfdeg : f.natDegree = d := hfd.trans hdeg
  have hdisc : f.discr ≠ 0 := by
    exact (hm.discr_ne_zero_iff_separable_map ℚ).mpr hif.separable
  obtain ⟨reps,μ,hμ,C,hC,hfac⟩ := balancedFactorizationDegree f (hfdeg.symm ▸ hd) θ hθ a
    (by exact_mod_cast ha)
  obtain ⟨B,hfixed⟩ := fixedCofactorDyadic f (by omega) θ hθ μ hμ
  obtain ⟨E,hE,hbox⟩ := boundedCofactorBox M.Carrier d (M.degree_eq.trans hfdeg)
  let L := 2*E*C+1
  have hL : 0 < L := by dsimp [L]; positivity
  let K := L^d * (B+1 : ℕ) * (d+1 : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hfac, primeDivisorsPerInput F hir (by omega), eventually_gt_atTop (1 : ℝ),
    eventually_gt_atTop (a : ℝ), eventually_gt_atTop (f.discr.natAbs : ℝ)] with X hf hmany hX hXa hXd
  intro P hP pairs
  have hPpos := (zero_lt_one.trans hX).trans_le hP
  let H := X * P^(-2/(d : ℝ))
  have hH : 0 ≤ H := mul_nonneg (zero_lt_one.trans hX).le (Real.rpow_pos_of_pos hPpos _).le
  obtain ⟨box,hcard,hinside⟩ := hbox (C*H) (mul_nonneg hC.le hH)
  let primes (n : ℕ) := (F.eval (n : ℤ)).natAbs.primeFactors.filter (fun p : ℕ => X ≤ (p : ℝ))
  let ns (β : 𝓞 M.Carrier) := {m : ℕ | (a : ℝ)*X < (m : ℝ) ∧ (m : ℝ) ≤ 2*((a : ℝ)*X) ∧
    ∃ α : 𝓞 M.Carrier, α^2*β = (μ : 𝓞 M.Carrier)*((m : 𝓞 M.Carrier)-θ)}
  let inputs (β : 𝓞 M.Carrier) := (Finset.Iic ⌊2*X⌋₊).filter fun n : ℕ => β ≠ 0 ∧ a*n ∈ ns β
  have hN (β : 𝓞 M.Carrier) : (inputs β).card ≤ B := by
    by_cases hβ : β = 0
    · simp [inputs,hβ]
    obtain ⟨hf,hb⟩ := hfixed β ((a : ℝ)*X) hβ
    have h := Finset.card_le_card_of_injOn (fun n : ℕ => a*n) (t := hf.toFinset)
      (s := inputs β) (fun n hn => hf.mem_toFinset.mpr (Finset.mem_filter.mp hn).2.2)
      (fun _ _ _ _ h => (Nat.mul_right_inj ha.ne').mp h)
    exact h.trans ((Set.ncard_eq_toFinset_card _ hf).symm.le.trans hb)
  let cover := box.biUnion fun β => (inputs β).biUnion fun n => (primes n).image (Prod.mk n)
  have hsub : pairs ⊆ (cover : Set (ℕ × ℕ)) := by
    rintro ⟨n,p⟩ ⟨hn,hn',hp,hPp,hdiv⟩
    have hxp := hP.trans hPp
    have hap : a < p := by exact_mod_cast hXa.trans_le hxp
    have hdis : f.discr.natAbs < p := by exact_mod_cast hXd.trans_le hxp
    have hpd := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hdisc) hdis)
    have hval := (heval p hp (Nat.not_dvd_of_pos_of_lt ha hap) n).mp hdiv
    have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hnlo : (a : ℝ)*X < ((a*n : ℕ) : ℝ) := by
      exact_mod_cast (mul_lt_mul_of_pos_left hn haR)
    have hnhi : ((a*n : ℕ) : ℝ) ≤ 2*((a : ℝ)*X) := by
      push_cast
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hn' haR.le
    obtain ⟨_,_,_,α,β,he,_,hemb⟩ := hf (a*n) p hnlo (by simpa only [mul_assoc] using hnhi)
      hp.pos hpd (by simpa using hval)
    have hb : β ∈ box := by
      apply hinside
      intro σ
      apply ((hemb σ).2.2).trans
      rw [hfdeg]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hPpos hPp (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))) (zero_lt_one.trans hX).le) hC.le
    have hnz : β ≠ 0 := by
      have hLower := (hemb ((RingHom.equivRatAlgHom M.Carrier ℂ) (Classical.arbitrary (M.Carrier →+* ℂ)))).2.1
      intro hz
      simp [hz] at hLower
      exact (not_le_of_gt (div_pos (mul_pos (zero_lt_one.trans hX) (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr hp.pos) _)) hC)) hLower
    have hni : n ∈ inputs β := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor hn'),
      hnz,hnlo,hnhi,α,he⟩
    have hn0 := OAI.QuarticPowerFree.rational_irreducible_eval_ne_zero F hir (by omega) n
    have hpdiv := (dvd_pow_self (p : ℤ) two_ne_zero).trans hdiv
    have hppr : p ∈ primes n := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,by simpa using Int.natAbs_dvd_natAbs.mpr hpdiv,Int.natAbs_ne_zero.mpr hn0⟩,hxp⟩
    exact Finset.mem_biUnion.mpr ⟨β,hb,Finset.mem_biUnion.mpr ⟨n,hni,Finset.mem_image_of_mem _ hppr⟩⟩
  have hcnt : cover.card ≤ box.card * (B*(d+1)) := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _β ∈ box, B*(d+1) := by
        apply Finset.sum_le_sum
        intro β _
        apply Finset.card_biUnion_le.trans
        calc
          _ ≤ ∑ _n ∈ inputs β, (d+1) := by
            apply Finset.sum_le_sum
            intro n hn
            apply Finset.card_image_le.trans
            rw [← hdeg]
            exact hmany n ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Iic.mp (Finset.mem_filter.mp hn).1))
          _ = (inputs β).card*(d+1) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (hN β)
      _ = _ := by simp
  have hpow : H^d = X^d/P^2 := by
    rw [show H = X*P^(-2/(d:ℝ)) from rfl,mul_pow,← Real.rpow_mul_natCast hPpos.le]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hdp.ne'),Real.rpow_neg hPpos.le,Real.rpow_two,div_eq_mul_inv]
  have arch : (2*E*(C*H)+1)^d ≤ L^d*(1+X^d/P^2) := by
    rw [← hpow]
    by_cases small : H ≤ 1
    · apply (pow_le_pow_left₀ (by positivity) (show 2*E*(C*H)+1 ≤ L by
        dsimp [L]; nlinarith [mul_nonneg (show 0 ≤ 2*E*C by positivity) (sub_nonneg.mpr small)]) d).trans
      exact le_mul_of_one_le_right (pow_nonneg hL.le _) (by linarith [pow_nonneg hH d])
    · calc
        _ ≤ (L*H)^d := pow_le_pow_left₀ (by positivity) (by dsimp [L]; nlinarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  refine ⟨cover.finite_toSet.subset hsub,?_⟩
  have hcnt' := (Set.ncard_le_ncard hsub cover.finite_toSet).trans ((Set.ncard_coe_finset _).le.trans hcnt)
  calc
    (pairs.ncard : ℝ) ≤ (box.card : ℝ)*((B : ℝ)*(d+1)) := by exact_mod_cast hcnt'
    _ ≤ L^d*(1+X^d/P^2)*((B : ℝ)*(d+1)) :=
      mul_le_mul_of_nonneg_right (hcard.trans arch) (by positivity)
    _ ≤ K*(1+X^d/P^2) := by dsimp [K]; push_cast; nlinarith [mul_nonneg (mul_nonneg
      (pow_nonneg hL.le d) (show 0 ≤ 1+X^d/P^2 by positivity)) (show 0 ≤ (d:ℝ)+1 by positivity)]

/-- The quintic fixed-cofactor bound holds uniformly for prime segments with P ≥ X. -/
theorem fixedCofactorSegment (F : IntPoly) (hF : IrreducibleQuintic F) :
    CofactorBound F 1 := by
  obtain ⟨C,hC,h⟩ := cofactorPairTail F 5 (Or.inr rfl) hF.1 hF.2
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hx
  intro P hP
  obtain ⟨hfinite,hbound⟩ := hx P (by simpa using hP)
  have hsub : divisionPairs F X (fun p => P ≤ (p : ℝ) ∧ (p : ℝ) < 2*P) ⊆
      divisionPairs F X (fun p => P ≤ (p : ℝ)) :=
    fun _ hu => ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1.1,hu.2.2.2.2⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfinite)).trans hbound

end
end SquareFreeQuintic
