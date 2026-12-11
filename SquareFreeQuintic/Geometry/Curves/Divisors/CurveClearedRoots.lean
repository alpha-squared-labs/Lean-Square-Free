/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveSplittingDivisors
public import TauCeti.Algebra.Polynomial.Homogenize.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! Integral linear factors of a binary denominator, including the root at infinity. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset NumberField Polynomial
open scoped NumberField NNReal
noncomputable section

/-- A root of the monic integral normalization yields a divisor of the
cleared right-hand integer at every parameter, allowing arbitrary multiplicity. -/
theorem curveClearedRootDivisor (K : Type*) [Field K] [NumberField K] (G : MvPolynomial (Fin 2) ℤ)
    (n : ℕ) (hom : G.IsHomogeneous n) (p : Polynomial ℤ)
    (dehom : MvPolynomial.aeval ![Polynomial.X,1] G=p) (degree : 0<p.natDegree)
    (α : 𝓞 K) (root : (p.integralNormalization.map (Int.castRingHom (𝓞 K))).IsRoot α)
    (M s t : ℤ) (dvd : MvPolynomial.eval ![s,t] G∣M) :
    (p.leadingCoeff:𝓞 K)*s-α*t ∣ ((p.leadingCoeff^(p.natDegree-1)*M:ℤ):𝓞 K) := by
  let φ := Int.castRingHom (𝓞 K)
  have id : p.homogenize n=G := Polynomial.homogenize_eq_of_isHomogeneous hom dehom
  have hn : p.natDegree≤n := dehom ▸ hom.natDegree_aeval_X_one_le
  have upper : (p.integralNormalization.map φ).natDegree≤n :=
    natDegree_map_le.trans ((le_of_eq natDegree_integralNormalization).trans hn)
  have ad := sub_mul_dvd_eval_homogenize root upper ![φ (p.leadingCoeff*s),φ t]
  have composition : φ ∘ ![p.leadingCoeff*s,t]=![φ (p.leadingCoeff*s),φ t] :=
    funext fun i => by fin_cases i <;> rfl
  have eqn := eval_homogenize_integralNormalization (p := p) degree n s t
  rw [id] at eqn
  have div' := (mul_dvd_mul_left (p.leadingCoeff^(p.natDegree-1)) dvd)
  apply dvd_trans _ (map_dvd φ div')
  change φ p.leadingCoeff*φ s-α*φ t ∣ φ (p.leadingCoeff^(p.natDegree-1)*MvPolynomial.eval ![s,t] G)
  rw [←eqn,MvPolynomial.map_eval,composition,←homogenize_map]
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,map_mul] using ad

/-- The omitted leading degree in a homogenization is precisely a factor
at infinity. Its value t divides the same rational integer. -/
theorem curveInfinityRootDivisor (G : MvPolynomial (Fin 2) ℤ) (n : ℕ) (hom : G.IsHomogeneous n)
    (p : Polynomial ℤ) (dehom : MvPolynomial.aeval ![Polynomial.X,1] G=p) (drop : p.natDegree<n)
    (M s t : ℤ) (dvd : MvPolynomial.eval ![s,t] G∣M) : t∣M := by
  have id : p.homogenize n=G := Polynomial.homogenize_eq_of_isHomogeneous hom dehom
  rw [←id,homogenize_eq_X_pow_mul_homogenize_natDegree drop.le,map_mul,map_pow,MvPolynomial.eval_X] at dvd
  exact (dvd_mul_of_dvd_left (dvd_pow_self t (by omega : n-p.natDegree≠0)) _).trans dvd

/-- Every conjugate of an integral normalized root satisfies the same Cauchy
bound, with no dependence on the splitting field or a chosen complex place. -/
theorem curveClearedRootHouse (K : Type*) [Field K] [NumberField K] (p : Polynomial ℤ)
    (nz : p≠0) (B : ℝ) (one : 1≤B) (coeff : ∀ i, |(p.coeff i:ℝ)|≤B)
    (α : 𝓞 K) (root : (p.integralNormalization.map (Int.castRingHom (𝓞 K))).IsRoot α) :
    house (α:K)≤B^(p.natDegree+1)+1 := by
  let q := p.integralNormalization
  let f := q.map (Int.castRingHom ℂ)
  have monic : f.Monic := (monic_integralNormalization nz).map _
  have bound (i : ℕ) : ‖f.coeff i‖≤B^(p.natDegree+1) := by
    rw [show f.coeff i=(q.coeff i:ℂ) from coeff_map ..,Complex.norm_intCast,show q=p.integralNormalization from rfl,integralNormalization_coeff]
    split_ifs
    · simpa using one_le_pow₀ one (n := p.natDegree+1)
    · push_cast
      rw [abs_mul,abs_pow]
      rw [pow_succ]
      exact (mul_le_mul (coeff i) ((pow_le_pow_left₀ (abs_nonneg _) (coeff p.natDegree) _).trans
        (pow_le_pow_right₀ one (by omega : p.natDegree-1-i≤p.natDegree))) (by positivity) (zero_le_one.trans one)).trans_eq (mul_comm ..)
  have root' (σ : K →+* ℂ) : f.IsRoot (σ (α:K)) := by
    let τ := σ.comp (algebraMap (𝓞 K) K)
    have r := root.map τ
    rw [Polynomial.map_map,show τ.comp (Int.castRingHom (𝓞 K))=Int.castRingHom ℂ from Subsingleton.elim ..] at r
    exact r
  let C : ℝ≥0 := ⟨B^(p.natDegree+1),by positivity⟩
  have sup : (range f.natDegree).sup (fun i => ‖f.coeff i‖₊)≤C := Finset.sup_le fun i _ => bound i
  have cauchy : f.cauchyBound≤C+1 := by
    simpa [Polynomial.cauchyBound,monic.leadingCoeff] using add_le_add_right sup 1
  rw [house_eq_sup']
  change ((univ.sup' univ_nonempty (fun σ : K →+* ℂ => ‖σ (α:K)‖₊):ℝ≥0):ℝ)≤(C+1:ℝ≥0)
  exact_mod_cast (sup'_le univ_nonempty _ (fun σ _ =>
    (show ‖σ (α:K)‖₊≤C+1 from (root' σ).norm_lt_cauchyBound monic.ne_zero |>.le.trans cauchy)))

end
end SquareFreeQuintic
