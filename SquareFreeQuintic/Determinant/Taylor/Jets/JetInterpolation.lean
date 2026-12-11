/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Jets.JetKernel
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.BoundaryInterpolation
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Binomial

@[expose] public section

namespace SquareFreeQuintic
open scoped BigOperators
noncomputable section

/-- Coefficient at u of the Taylor expansion of ∑ cₑ(1+x)ᵉ at x = 0. -/
def laurentJet {j : ℕ} (c : (Fin j → ℤ) →₀ ℂ) (u : Fin j → ℕ) : ℂ :=
  ∑ e ∈ c.support, c e * ∏ i, ((Ring.choose (e i) (u i) : ℤ) : ℂ)

/-- Multiplication by one exponent in the product binomial basis raises the
Taylor index in that coordinate by at most one. -/
theorem binomialJet_mul_coordinate {j : ℕ} (e : Fin j → ℤ) (u : Fin j → ℕ) (i : Fin j) :
    let B := fun v : Fin j → ℕ => ∏ t, ((Ring.choose (e t) (v t) : ℤ) : ℂ)
    (e i : ℂ) * B u = (u i : ℂ) * B u +
      ((u i : ℂ)+1) * B (Function.update u i (u i+1)) := by
  classical
  dsimp only
  let b (t : Fin j) := ((Ring.choose (e t) (u t) : ℤ) : ℂ)
  let b' (t : Fin j) := ((Ring.choose (e t) (Function.update u i (u i+1) t) : ℤ) : ℂ)
  change (e i : ℂ)*(∏ t, b t) = _*(∏ t, b t) + _*(∏ t, b' t)
  have he : ∏ t ∈ Finset.univ.erase i, b' t = ∏ t ∈ Finset.univ.erase i, b t :=
    Finset.prod_congr rfl (fun t ht => by simp [b,b',Function.update_of_ne (Finset.ne_of_mem_erase ht)])
  rw [← Finset.mul_prod_erase _ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ b' (Finset.mem_univ i), he]
  have recurrence := Ring.choose_smul_choose (e i) (Nat.le_succ (u i))
  have recurrence' : ((u i : ℂ)+1) * ((Ring.choose (e i) (u i+1) : ℤ) : ℂ) =
      ((Ring.choose (e i) (u i) : ℤ) : ℂ) * ((e i : ℂ)-u i) := by
    exact_mod_cast (by simpa [nsmul_eq_mul] using recurrence :
      ((u i : ℤ)+1)*Ring.choose (e i) (u i+1) = Ring.choose (e i) (u i)*(e i-u i))
  simp only [b,b',Function.update_self]
  linear_combination -(∏ t ∈ Finset.univ.erase i, ((Ring.choose (e t) (u t) : ℤ) : ℂ)) * recurrence'

theorem jet_of_interpolates {j l s d : ℕ} (hd : Interpolates j l s d)
    (c : (Fin j → ℤ) →₀ ℂ) (hc : c ≠ 0) (hs : ↑c.support ⊆ laurentSupport j l s) :
    ∃ u : Fin j → ℕ, (∑ i, u i) ≤ d ∧ laurentJet c u ≠ 0 := by
  classical
  by_contra! vanish
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr hc
  obtain ⟨P,hdeg,hval⟩ := hd (fun e => if e = a then 1 else 0)
  let B (e : Fin j → ℤ) (u : Fin j → ℕ) := ∏ i, ((Ring.choose (e i) (u i) : ℤ) : ℂ)
  let moment (Q : MvPolynomial (Fin j) ℚ) (u : Fin j → ℕ) := ∑ e ∈ c.support,
    c e * ((MvPolynomial.eval (fun i => (e i : ℚ)) Q : ℚ) : ℂ) * B e u
  have monom (m : Fin j →₀ ℕ) (q : ℚ) : ∀ u, (MvPolynomial.monomial m q).totalDegree +
      (∑ i, u i) ≤ d → moment (MvPolynomial.monomial m q) u = 0 := by
    apply MvPolynomial.induction_on_monomial (motive := fun Q => ∀ u, Q.totalDegree +
      (∑ i, u i) ≤ d → moment Q u = 0)
    · intro r u hu
      have hz := vanish u (by simpa using hu)
      change ∑ e ∈ c.support, c e * B e u = 0 at hz
      simpa [moment, mul_comm, mul_left_comm, mul_assoc, Finset.mul_sum] using congrArg (fun z => (r : ℂ)*z) hz
    · intro Q i ih u hu
      by_cases hQ : Q = 0
      · simp [hQ,moment]
      rw [MvPolynomial.totalDegree_mul_of_isDomain hQ (MvPolynomial.X_ne_zero i), MvPolynomial.totalDegree_X] at hu
      let v := Function.update u i (u i+1)
      have hv : (∑ t, v t) = (∑ t, u t)+1 := by
        rw [← Finset.add_sum_erase _ v (Finset.mem_univ i), ← Finset.add_sum_erase _ u (Finset.mem_univ i)]
        have eqn : ∑ t ∈ Finset.univ.erase i, v t = ∑ t ∈ Finset.univ.erase i, u t :=
          Finset.sum_congr rfl (fun t ht => Function.update_of_ne (Finset.ne_of_mem_erase ht) ..)
        simp [v,eqn,add_right_comm] at *
      have hz := ih u (by omega)
      have hz' := ih v (by omega)
      calc
        moment (Q * MvPolynomial.X i) u = (u i : ℂ)*moment Q u + ((u i : ℂ)+1)*moment Q v := by
          simp only [moment, map_mul, MvPolynomial.eval_X, Rat.cast_mul, Rat.cast_intCast,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          have hrec := binomialJet_mul_coordinate e u i
          change (e i : ℂ)*B e u = (u i : ℂ)*B e u + ((u i : ℂ)+1)*B e v at hrec
          linear_combination c e * ((MvPolynomial.eval (fun t => (e t : ℚ)) Q : ℚ) : ℂ) * hrec
        _ = 0 := by rw [hz,hz']; ring
  have vanishP : moment P 0 = 0 := by
    calc
      _ = ∑ m ∈ P.support, moment (MvPolynomial.monomial m (P.coeff m)) 0 := by
        conv_lhs => rw [P.as_sum]
        simp only [moment,map_sum,Rat.cast_sum,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = 0 := Finset.sum_eq_zero (fun m hm => monom m _ 0 (by
        simpa using (MvPolynomial.totalDegree_monomial_le m (P.coeff m)).trans ((MvPolynomial.le_totalDegree hm).trans hdeg)))
  have eval (e : Fin j → ℤ) (he : e ∈ c.support) :
      ((MvPolynomial.eval (fun i => (e i : ℚ)) P : ℚ) : ℂ) = if e = a then 1 else 0 := by
    rw [hval e (hs he)]
    split <;> simp
  have extract : moment P 0 = c a := calc
    _ = ∑ e ∈ c.support, if e = a then c e else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [eval e he]
      by_cases h : e = a <;> simp [B,h]
    _ = _ := by simp [ha]
  exact (Finsupp.mem_support_iff.mp ha) (extract.symm.trans vanishP)

/-- Layer e has residual bidegree (λ−2e,s−e) after removing L₀ᵉ. -/
def weightedContactOrder (l s : ℕ) (w ξ : ℝ) (d : ℕ → ℕ → ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (min (l/2) s + 1))).Nonempty)
    fun e => (e.val : ℝ)*(1-ξ) + w*d (l-2*e.val) (s-e.val)

/-- Laurent-coefficient step, for the nonzero layers of a normalized limit. -/
theorem weightedBoundaryJet {j l s : ℕ} (w ξ : ℝ) (hw : 0 ≤ w) (d : ℕ → ℕ → ℕ)
    (c : Fin (min (l/2) s + 1) → (Fin j → ℤ) →₀ ℂ) (hc : ∃ e, c e ≠ 0)
    (hs : ∀ e, ↑(c e).support ⊆ laurentSupport j (l-2*e.val) (s-e.val))
    (hd : ∀ e : Fin (min (l/2) s + 1),
      Interpolates j (l-2*e.val) (s-e.val) (d (l-2*e.val) (s-e.val))) :
    ∃ (e : Fin (min (l/2) s + 1)) (u : Fin j → ℕ),
      (e.val : ℝ)*(1-ξ) + w*(∑ i, u i : ℕ) ≤ weightedContactOrder l s w ξ d ∧
      laurentJet (c e) u ≠ 0 := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨u,hu,hjet⟩ := jet_of_interpolates (hd e) (c e) he (hs e)
  refine ⟨e,u,le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hw) _) ?_,hjet⟩
  exact Finset.le_sup' (fun z : Fin (min (l/2) s + 1) =>
    (z.val : ℝ)*(1-ξ) + w*d (l-2*z.val) (s-z.val)) (Finset.mem_univ e)

/-- Interpolation bounds in four coordinates, including the exact pure-degree orders. -/
theorem boundaryInterpolation (l s : ℕ) :
    (∀ d, Interpolates 4 l 0 d ↔ l ≤ d) ∧ (∀ d, Interpolates 4 0 s d ↔ s ≤ d) ∧
    Interpolates 4 1 s (2*s+1) ∧ Interpolates 4 l 1 (2*l+1) ∧
    Interpolates 4 l s (3*(l+s)) ∧
    ∀ row ∈ ([(2,1,5), (3,1,6), (4,1,8), (2,2,7), (2,3,9), (3,2,9),
       (2,4,11), (3,3,11), (4,2,10)] : List (ℕ × ℕ × ℕ)),
       Interpolates 4 row.1 row.2.1 row.2.2 := by
  have mono {j a b n m : ℕ} (h : Interpolates j a b n) (hn : n ≤ m) : Interpolates j a b m := by
    intro f
    obtain ⟨P,hP,he⟩ := h f
    exact ⟨P,hP.trans hn,he⟩
  obtain ⟨hl,hs⟩ := pureBoundaryUpper 4 l s
  obtain ⟨h1s,hl1⟩ := singleBoundaryUpper 4 l s
  exact ⟨fun d => ⟨(pureBoundaryLower 4 0 l s d).1,mono hl⟩,
    fun d => ⟨(pureBoundaryLower 4 0 l s d).2,mono hs⟩,
    h1s,hl1,generalBoundaryUpper 4 l s,interpolationTable⟩

/-- Explicit interpolation orders with two, three and four homogeneous coordinates at arbitrary bidegree. -/
theorem lowDimensionalInterpolation (l s : ℕ) :
    Interpolates 2 l s (2*(l+s)) ∧ Interpolates 3 l s (2*(l+s) + (min l s - 1)) ∧
    Interpolates 4 l s (2*(l+s) + 2*(min l s - 1)) :=
  twoToFourInterpolation l s

end
end SquareFreeQuintic
