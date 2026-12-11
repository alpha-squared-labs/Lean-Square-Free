/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPairedRulingOrders
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingLocalRing
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonCurvePrime
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

/-! The zero fixed contribution on the actual affine polynomial pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial IsLocalRing UniqueFactorizationMonoid
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ

private theorem leftRatioTranscendentalInResidue {K : Type} [Field K] [Algebra ℂ K] {p : Fin 2 → K} {π : A}
    (prime : Prime π) (B : QuadricAffinePrimeLocalRing p π) (a : Fin 5 → A) (pivot : Fin 5)
    (x : Fin 5 → B.R) (normalized : ∀ j, x j*B.evaluate (a pivot) = B.evaluate (a j))
    (one : (1 : A) ∈ Submodule.span ℂ (Set.range a))
    (axes : ∀ j : Fin 2, (X j : A) ∈ Submodule.span ℂ (Set.range a)) :
    ∃ j : Fin 5, Transcendental ℂ (residue B.R (x j)) := by
  classical
  by_contra! all
  let L := ResidueField B.R
  let red : B.R →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ B.R L
  let t : A →ₐ[ℂ] L := red.comp B.evaluate
  have algebraic (j : Fin 5) : IsAlgebraic ℂ (residue B.R (x j)) :=
    Classical.not_not.mp (all j)
  choose b hb using fun j => algebraicComplexScalar (algebraic j)
  have onCoord (j : Fin 5) : t (a j) = algebraMap ℂ L (b j) * t (a pivot) := by
    change red (B.evaluate (a j)) = algebraMap ℂ L (b j) * red (B.evaluate (a pivot))
    rw [← normalized j,map_mul,show red (x j) = algebraMap ℂ L (b j) from (hb j).symm]
  have onSpan (Q : A) (inSpan : Q ∈ Submodule.span ℂ (Set.range a)) :
      ∃ b₀ : ℂ, t Q = algebraMap ℂ L b₀ * t (a pivot) := by
    obtain ⟨c,identity⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp inSpan
    refine ⟨∑ j,c j*b j,?_⟩
    simp only [← identity,map_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [map_smul,Algebra.smul_def,onCoord,map_mul,mul_assoc]
  obtain ⟨b₀,base⟩ := onSpan 1 one
  rw [map_one] at base
  have live : b₀ ≠ 0 := by
    intro zero
    simp [zero] at base
  choose c hc using fun j : Fin 2 => onSpan (X j) (axes j)
  have residueX (j : Fin 2) : t (X j) = algebraMap ℂ L (c j/b₀) := by
    calc
      _ = algebraMap ℂ L (c j)*t (a pivot) := hc j
      _ = algebraMap ℂ L (c j/b₀)*(algebraMap ℂ L b₀*t (a pivot)) := by
        rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ live]
      _ = _ := by rw [← base,mul_one]
  let a₀ := c 0/b₀
  let a₁ := c 1/b₀
  have dvd (j : Fin 2) : π ∣ X j - C (c j/b₀) := by
    apply (B.atPrime _).mp
    apply (residue_eq_zero_iff _).mp
    change t (X j - C (c j/b₀)) = 0
    rw [map_sub,residueX,show t (C (c j/b₀)) = algebraMap ℂ L (c j/b₀) from t.commutes _,sub_self]
  have rel : IsRelPrime (X (0 : Fin 2)-C a₀ : A) (X 1-C a₁) :=
    (rulingFactorPrime 1 0 (by decide) a₀).irreducible.isRelPrime_iff_not_dvd.mpr (by
      intro h
      have zero := (quadricPencilRestrictZero 1 0 (by decide) a₀ _).mpr h
      exact Polynomial.X_sub_C_ne_zero a₁ (by simpa [quadricPencilRestrict] using zero))
  exact prime.not_isUnit (rel (dvd 0) (dvd 1))

set_option maxHeartbeats 1400000 in
private theorem zeroFixedAtAffinePrime {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (z : ℂ) (i : Fin 5) (zero : branchTimeCoordinateLeft D z i = 0)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (gen : IntermediateField.adjoin ℂ (Set.range p) = ⊤)
    (s : K) (snz : s ≠ 0) (a : Fin 5 → A) (actual : ∀ j, aeval p (a j) = s*D.a j)
    (one : (1 : A) ∈ Submodule.span ℂ (Set.range a))
    (axes : ∀ j : Fin 2, (X j : A) ∈ Submodule.span ℂ (Set.range a))
    (π : A) (prime : Prime π) (coordinate : π ∣ a i) (reduced : ¬π^2 ∣ a i)
    (separate : ∀ j, j ≠ i → ¬π ∣ a j) (N L : A) (primitive : IsRelPrime N L)
    (ratio : aeval p N = D.n*aeval p L) : π^2 ∣ N-C (D.θ i)*L := by
  obtain ⟨B⟩ := quadricAffinePrimeLocalRing p ind gen π prime
  let R := B.R
  let t := B.evaluate
  have unitOf (Q : A) (h : ¬π ∣ Q) : IsUnit (t Q) :=
    notMem_maximalIdeal.mp (fun q => h ((B.atPrime Q).mp q))
  let j := i+1
  have apart : j ≠ i := by simp [j]
  let u : Rˣ := (unitOf (a j) (separate j apart)).unit
  have pivot : (u : R) = t (a j) := (unitOf (a j) (separate j apart)).unit_spec
  let x (k : Fin 5) : R := t (a k)*(↑u⁻¹:R)
  have times (k : Fin 5) : x k*t (a j) = t (a k) := by
    rw [← pivot]
    exact u.inv_mul_cancel_right _
  have oneX : x j = 1 := by
    change t (a j)*(↑u⁻¹:R) = 1
    rw [← pivot,Units.mul_inv]
  have value (k : Fin 5) : algebraMap R K (x k) = D.a k/D.a j := by
    apply (eq_div_iff (D.unitCoords _).1).mpr
    have equal := congrArg (algebraMap R K) (times k)
    have ev (k : Fin 5) : algebraMap R K (t (a k)) = s*D.a k := (B.value _).trans (actual k)
    rw [map_mul,ev,ev,mul_left_comm (algebraMap R K (x k)) s] at equal
    exact mul_left_cancel₀ snz equal
  obtain ⟨Q,hQ⟩ := coordinate
  have Qunit : IsUnit (t Q) := unitOf Q (by
    rintro ⟨r,hr⟩
    exact reduced ⟨r,by rw [hQ,hr,pow_two,mul_assoc]⟩)
  have associated : Associated (t π) (x i) := by
    have form : x i = t π*(t Q*(↑u⁻¹:R)) := by
      change t (a i)*(↑u⁻¹:R) = _
      rw [hQ,map_mul,mul_assoc]
    rw [form]
    exact associated_mul_unit_right _ _ (Qunit.mul (u⁻¹).isUnit)
  obtain ⟨param,transcend⟩ := leftRatioTranscendentalInResidue prime B a j x times one axes
  have localPrimitive : IsUnit (t N) ∨ IsUnit (t L) := by
    by_contra! bad
    have dvd (P : A) (dead : ¬ IsUnit (t P)) : π ∣ P := by
      by_contra h
      exact dead (unitOf P h)
    exact prime.not_isUnit (primitive (dvd N bad.1) (dvd L bad.2))
  have valueTime : algebraMap R K (t N) = D.n*algebraMap R K (t L) :=
    (B.value N).trans (ratio.trans (congrArg (D.n * ·) (B.value L).symm))
  have root := quadricZeroFixedRootSquare D full mixed z i j param zero x oneX value
    (associated.irreducible_iff.mp B.uniformizer) (fun k hk => (unitOf _ (separate k hk)).mul (u⁻¹).isUnit)
    transcend (t N) (t L) localPrimitive valueTime
  apply B.descend 2
  have valueMember : t (N-C (D.θ i)*L) = t N-algebraMap ℂ R (D.θ i)*t L := by
    rw [map_sub,map_mul,show t (C (D.θ i)) = algebraMap ℂ R (D.θ i) from t.commutes _]
  rw [valueMember]
  exact (associated.pow_pow (n := 2)).dvd.trans root

set_option maxHeartbeats 1300000 in
/-- In a polynomial chart of the actual left image, a reduced coordinate
section with no shared component contributes its whole square. -/
theorem quadricZeroFixedAffineRootSquare {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d)
    (z : ℂ) (i : Fin 5) (zero : branchTimeCoordinateLeft D z i = 0)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (gen : IntermediateField.adjoin ℂ (Set.range p) = ⊤)
    (s : K) (snz : s ≠ 0) (a : Fin 5 → A) (actual : ∀ j, aeval p (a j) = s*D.a j)
    (one : (1 : A) ∈ Submodule.span ℂ (Set.range a))
    (axes : ∀ j : Fin 2, (X j : A) ∈ Submodule.span ℂ (Set.range a))
    (reduced : Squarefree (a i)) (off : ∀ j, j ≠ i → IsRelPrime (a i) (a j))
    (N L : A) (primitive : IsRelPrime N L) (ratio : aeval p N = D.n*aeval p L) :
    (a i)^2 ∣ N-C (D.θ i)*L := by
  classical
  let F := N-C (D.θ i)*L
  change (a i)^2 ∣ F
  by_cases live : F = 0
  · rw [live]
    exact dvd_zero _
  let _ : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  have aLive := reduced.ne_zero
  have nodup := (squarefree_iff_nodup_normalizedFactors aLive).mp reduced
  rw [pow_two,dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero aLive aLive) live,
    normalizedFactors_mul aLive aLive,Multiset.le_iff_count]
  intro π
  by_cases h : π ∈ normalizedFactors (a i)
  · have irred := irreducible_of_normalized_factor π h
    have prop := zeroFixedAtAffinePrime D full mixed z i zero p ind gen s snz a actual one axes
      π irred.prime (dvd_of_mem_normalizedFactors h) (fun hh => irred.not_isUnit (reduced π (by
        simpa only [pow_two] using hh)))
      (fun k hk hp => irred.not_isUnit (off k hk (dvd_of_mem_normalizedFactors h) hp)) N L primitive ratio
    have compare := Multiset.le_iff_count.mp ((dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero 2 irred.ne_zero) live).mp prop) π
    rw [irred.normalizedFactors_pow,normalize_normalized_factor _ h] at compare
    simp only [Multiset.count_replicate_self] at compare
    have cap := Multiset.nodup_iff_count_le_one.mp nodup π
    rw [Multiset.count_add]
    omega
  · simp only [Multiset.count_add,Multiset.count_eq_zero_of_notMem h,zero_add,Nat.zero_le]

end
end SquareFreeQuintic
