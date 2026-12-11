/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The auxiliary modulus argument for the unequal affine boxes. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial
noncomputable section

/-- The two selected integral coordinates give successive parameter degrees,
so every square evaluation determinant at distinct parameters is nonzero. -/
theorem curveWeightedColumns (x y : Polynomial ℤ) {b n : ℕ} (hx : x.natDegree=1)
    (hb : 0<b) (hy : y.natDegree=b) (t : Fin n → ℤ) (inj : Function.Injective t) :
    let f (j : Fin n) := x^(j.val%b)*y^(j.val/b)
    (∀ j : Fin n,(f j).natDegree=j.val) ∧
      (Matrix.of (fun i j : Fin n => (f j).eval (t i))).det≠0 := by
  intro f
  have nx : x≠0 := by intro h; simp [h] at hx
  have ny : y≠0 := by intro h; simp [h] at hy; omega
  have degree (j : Fin n) : (f j).natDegree=j.val := by
    simp only [f,natDegree_mul (pow_ne_zero _ nx) (pow_ne_zero _ ny),natDegree_pow,hx,hy,mul_one]
    simpa only [Nat.mul_comm] using Nat.mod_add_div j.val b
  refine ⟨degree,?_⟩
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ _ (fun j => (degree j).le),Matrix.det_mul]
  apply mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  rw [Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular f (fun j => (degree j).le))]
  apply prod_ne_zero_iff.mpr
  intro i _
  change (f i).coeff i.val≠0
  rw [← degree i,coeff_natDegree,leadingCoeff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)

/-- Each pair of congruent parameter rows supplies one factor of the modulus.
Column denominators coprime to the modulus can be cancelled over the integers. -/
theorem curveWeightedResidueDet {n : ℕ} (q : ℤ) (t : Fin n → ℤ) (z : ℤ)
    (same : ∀ i,q∣t i-z) (f : Fin n → Polynomial ℤ) (degree : ∀ i,(f i).natDegree ≤ i.val)
    (A : Matrix (Fin n) (Fin n) ℤ) (g : Fin n → ℤ) (cop : ∀ i,IsCoprime q (g i))
    (evals : ∀ i j,(f j).eval (t i)=g j*A i j) :
    q^(∑ i : Fin n,(Ioi i).card)∣A.det := by
  let N := ∑ i : Fin n,(Ioi i).card
  have differences (i j : Fin n) : q∣t j-t i := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (same j) (same i)
  have van : q^N∣(Matrix.vandermonde t).det := by
    rw [Matrix.det_vandermonde]
    dsimp only [N]
    rw [←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => differences i j)
  have h := dvd_mul_of_dvd_left van (Matrix.of (fun i j : Fin n => (f j).coeff i)).det
  rw [←Matrix.det_mul,←Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials t f degree] at h
  simp_rw [evals] at h
  rw [Matrix.det_mul_row] at h
  have prime : IsCoprime q (∏ i,g i) := IsCoprime.prod_right (fun i _ => cop i)
  exact prime.pow_left.dvd_of_dvd_mul_left h

/-- Separate column heights in the archimedean Leibniz bound, with no loss
from replacing the smaller right box by the common box. -/
theorem curveWeightedDetHeight {n b : ℕ} (x y : Fin n → ℤ) (U V : ℝ)
    (ux : ∀ i,|(x i:ℝ)|≤U) (vy : ∀ i,|(y i:ℝ)|≤V) :
    let A := Matrix.of (fun i j : Fin n => x i^(j.val%b)*y i^(j.val/b))
    |(A.det:ℝ)| ≤ n.factorial * ∏ j : Fin n,U^(j.val%b)*V^(j.val/b) := by
  intro A
  let B := A.map (Int.castRingHom ℝ)
  have cast : (A.det:ℝ)=B.det := (Int.castRingHom ℝ).map_det A
  rw [cast,Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), |σ.sign • ∏ j,B (σ j) j| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ j, |B (σ j) j| := by
      congr 1; ext σ
      exact ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).map_units_int_smul _ _).trans ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).map_prod _ _)
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j : Fin n,U^(j.val%b)*V^(j.val/b) := by
      apply sum_le_sum
      intro σ _
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      change |((x (σ j)^(j.val%b)*y (σ j)^(j.val/b):ℤ):ℝ)|≤_
      push_cast
      rw [abs_mul,abs_pow,abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ux _) _) (pow_le_pow_left₀ (abs_nonneg _) (vy _) _) (by positivity)
        (pow_nonneg ((abs_nonneg _).trans (ux j)) _)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

/-- A residue class cannot contain n distinct parameters under the weighted
determinant threshold. g and h are the fixed coordinate denominators of the slice. -/
theorem curveWeightedClassThreshold {b n q : ℕ} (hx : Polynomial ℤ) (hy : Polynomial ℤ)
    (linear : hx.natDegree=1) (hb : 0<b) (right : hy.natDegree=b) (g h : ℤ)
    (cg : IsCoprime (q:ℤ) g) (ch : IsCoprime (q:ℤ) h)
    (t x y : Fin n → ℤ) (inj : Function.Injective t) (z : ℤ) (same : ∀ i,(q:ℤ)∣t i-z)
    (leftVal : ∀ i,hx.eval (t i)=g*x i) (rightVal : ∀ i,hy.eval (t i)=h*y i)
    (U V : ℝ) (ux : ∀ i,|(x i:ℝ)|≤U) (vy : ∀ i,|(y i:ℝ)|≤V) :
    (q:ℝ)^(∑ i : Fin n,(Ioi i).card) ≤ n.factorial * ∏ j : Fin n,U^(j.val%b)*V^(j.val/b) := by
  let A := Matrix.of (fun i j : Fin n => x i^(j.val%b)*y i^(j.val/b))
  let f (j : Fin n) := hx^(j.val%b)*hy^(j.val/b)
  let den (j : Fin n) := g^(j.val%b)*h^(j.val/b)
  have vals (i j : Fin n) : (f j).eval (t i)=den j*A i j := by
    simp only [f,eval_mul,eval_pow,leftVal,rightVal,mul_pow,den,A,Matrix.of_apply]; ring
  obtain ⟨degrees,nonzero⟩ := curveWeightedColumns hx hy linear hb right t inj
  change (Matrix.of (fun i j : Fin n => (f j).eval (t i))).det≠0 at nonzero
  simp_rw [vals] at nonzero
  rw [Matrix.det_mul_row] at nonzero
  have nonzeroA : A.det≠0 := right_ne_zero_of_mul nonzero
  have div := curveWeightedResidueDet (q:ℤ) t z same f (fun i => (degrees i).le) A den
    (fun j => IsCoprime.mul_right cg.pow_right ch.pow_right) vals
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzeroA) (Int.natAbs_dvd_natAbs.mpr div)
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at lower
  have l : (q:ℝ)^(∑ i : Fin n,(Ioi i).card)≤(A.det.natAbs:ℝ) := by exact_mod_cast lower
  rw [Nat.cast_natAbs,Int.cast_abs] at l
  exact l.trans (curveWeightedDetHeight x y U V ux vy)

/-- Grouping by the integer parameter modulo q charges at most n points per
class once the archimedean cost is strictly below the divisibility threshold. -/
theorem curveWeightedModulusCount {ι : Type*} [Fintype ι] {b n q : ℕ} (hq : 0<q)
    (hx hy : Polynomial ℤ) (linear : hx.natDegree=1) (hb : 0<b) (right : hy.natDegree=b)
    (g h : ℤ) (cg : IsCoprime (q:ℤ) g) (ch : IsCoprime (q:ℤ) h)
    (t x y : ι → ℤ) (inj : Function.Injective t)
    (leftVal : ∀ i,hx.eval (t i)=g*x i) (rightVal : ∀ i,hy.eval (t i)=h*y i)
    (U V : ℝ) (ux : ∀ i,|(x i:ℝ)|≤U) (vy : ∀ i,|(y i:ℝ)|≤V)
    (cut : (n.factorial:ℝ)*(∏ j : Fin n,U^(j.val%b)*V^(j.val/b))<(q:ℝ)^(∑ i : Fin n,(Ioi i).card)) :
    Fintype.card ι≤q*n := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let label (i : ι) : ZMod q := (t i:ZMod q)
  by_contra! large
  have many : Fintype.card (ZMod q)*n<Fintype.card ι := by simpa using large
  obtain ⟨z,more⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card label many
  let S := univ.filter (fun i => label i=z)
  have count : Fintype.card (Fin n)≤Fintype.card ↥S := by simpa only [Fintype.card_fin,Fintype.card_coe] using more.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let j (i : Fin n) : ι := (e i).val
  have eqn (i : Fin n) : (q:ℤ)∣t (j i)-(z.val:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have cls : label (j i)=z := (mem_filter.mp (e i).property).2
    simpa only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] using cls
  exact cut.not_ge (curveWeightedClassThreshold hx hy linear hb right g h cg ch
    (t ∘ j) (x ∘ j) (y ∘ j) (inj.comp (Subtype.val_injective.comp e.injective)) _ eqn
    (fun i => leftVal _) (fun i => rightVal _) U V (fun i => ux _) (fun i => vy _))

end
end SquareFreeQuintic
