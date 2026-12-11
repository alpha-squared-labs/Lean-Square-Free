/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowSpatialBoundary
public import SquareFreeQuintic.Determinant.Taylor.Interpolation.WindowBoundaryInterpolation

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
noncomputable section
open scoped Classical

/-- In left degree one the affine Laurent exponent identifies the
original monomial. Its parity recovers each nonaxis left exponent, and
the two block degrees then recover both omitted exponents. -/
theorem leftLinearWindowExponentInjective {r s : ℕ} (P : BiPoly (r+1)) (degree : bidegree P 1 s) :
    Function.Injective (fun (m : ↥P.support) (j : Fin r) =>
      (m.val (.inl j.succ):ℤ)-2*m.val (.inr j.succ)) := by
  intro m n eq
  have small (a : ↥P.support) i : a.val (.inl i) ≤ 1 := (single_le_sum (f := fun j => a.val (.inl j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (degree _ a.property).1
  have same (j : Fin r) : m.val (.inl j.succ) = n.val (.inl j.succ) ∧ m.val (.inr j.succ) = n.val (.inr j.succ) := by
    have := congrFun eq j
    have := small m j.succ
    have := small n j.succ
    dsimp only at *; omega
  have axis (f g : Fin (r+1) → ℕ) (sum : (∑ i, f i) = ∑ i, g i) (other : ∀ j : Fin r, f j.succ = g j.succ) :
      f 0 = g 0 := by simpa [Fin.sum_univ_succ,other] using sum
  apply Subtype.ext
  ext (i|i) <;> cases i using Fin.cases with
  | zero =>
    first
    | exact axis _ _ ((degree _ m.property).1.trans (degree _ n.property).1.symm) (fun j => (same j).1)
    | exact axis _ _ ((degree _ m.property).2.trans (degree _ n.property).2.symm) (fun j => (same j).2)
  | succ j => first | exact (same j).1 | exact (same j).2

/-- In any nonzero left-linear biform a purely spatial coefficient of
order at most 2s+1 survives in the actual centered chart. -/
theorem leftLinearWindowSpatialJet {r s : ℕ} (roots : Fin (r+1) → ℂ) (p : windowEquationParameters r 1 s → ℂ)
    (nz : map (eval p) (windowEquationFamily r 1 s) ≠ 0) (units : ∀ i : Fin r, p (.inl (some i)) ≠ 0) :
    ∃ u : Fin r →₀ ℕ, (∑ j, u j) ≤ 2*s+1 ∧
      (map (eval p) (windowClearedEquation 1 s roots)).coeff (u.mapDomain some) ≠ 0 := by
  let P := map (eval p) (windowEquationFamily r 1 s)
  let z (j : Fin r) := p (.inl (some j))
  let n (m : ↥P.support) (j : Fin r) := windowSpatialExponent m.val j.succ
  let v (m : ↥P.support) := P.coeff m.val*∏ j, (z j)^n m j
  have deg : bidegree P 1 s := windowEquationFamilyDegree r 1 s p
  let f : ↥P.support ↪ (Fin r → ℤ) := ⟨_,leftLinearWindowExponentInjective P deg⟩
  have support (m : ↥P.support) : f m ∈ laurentSupport r 1 s := by
    obtain ⟨left,right⟩ := deg _ m.property
    rw [Fin.sum_univ_succ] at left right
    exact ⟨(fun j => m.val (.inl j.succ)),(fun j => m.val (.inr j.succ)),by dsimp only; omega,by dsimp only; omega,fun _ => rfl⟩
  have vn : v ≠ 0 := by
    obtain ⟨m,hm⟩ := MvPolynomial.ne_zero_iff.mp nz
    intro zero
    have val := congrFun zero (⟨m,mem_support_iff.mpr hm⟩ : ↥P.support)
    exact mul_ne_zero hm (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (units j))) val
  obtain ⟨u,hu,jet⟩ := windowInterpolationMoment (singleBoundaryUpper r 1 s).1 f v
    (fun m h => (h (support m)).elim) vn
  let x (m : ↥P.support) (j : Fin r) : ℤ := n m j
  have affine (m : ↥P.support) (j : Fin r) : (f m j:ℂ) = -(2*(s:ℂ))+∑ i : Fin r,
      (if j=i then (1:ℂ) else 0)*(x m i:ℂ) := by
    have sum := sum_erase_add univ (fun i => m.val (.inr i)) (mem_univ j.succ)
    rw [(deg _ m.property).2] at sum
    have eq : f m j = x m j-2*(s:ℤ) := by
      change (m.val (.inl j.succ):ℤ)-2*m.val (.inr j.succ) =
        ((m.val (.inl j.succ)+2*∑ i ∈ univ.erase j.succ, m.val (.inr i):ℕ):ℤ)-2*s
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; omega
    rw [eq]
    simp [ite_mul]; ring
  obtain ⟨b,order,nonzero⟩ := affineWindowBinomialJet v (fun m => f m) x (fun _ => -(2*(s:ℂ)))
    (fun j i => if j=i then 1 else 0) (fun m _ => affine m) ⟨u,hu,jet⟩
  let m := Finsupp.equivFunOnFinite.symm b
  refine ⟨m,order,?_⟩
  rw [windowSpatialCoefficient roots p units]
  apply mul_ne_zero _ (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (inv_ne_zero (units j))))
  let term (e : (Fin (r+1) ⊕ Fin (r+1)) →₀ ℕ) := (P.coeff e*∏ j, z j^windowSpatialExponent e j.succ)*
    ∏ j, ((windowSpatialExponent e j.succ).choose (b j):ℂ)
  change ∑ e ∈ P.support, term e ≠ 0
  rw [← sum_coe_sort P.support term]
  simpa only [term,windowBinomialRow,x,Ring.choose_natCast,Int.cast_natCast,v,n] using nonzero

end
end SquareFreeQuintic
