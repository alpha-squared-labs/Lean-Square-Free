/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.LeftLinear.LeftLinearWindowJet
public import SquareFreeQuintic.Determinant.Taylor.Relations.RightLinearWindowPencil

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset
open scoped Classical
noncomputable section

/-- Binomial moments on the homogeneous Laurent boundary give the exact
purely spatial Taylor coefficients of the original cleared relation. -/
theorem windowSpatialBoundaryMoment {r l s : ℕ} (roots : Fin (r+1) → ℂ)
    (p : windowEquationParameters r l s → ℂ) (units : ∀ j : Fin r, p (.inl (some j)) ≠ 0)
    (u : Fin r →₀ ℕ) :
    let P := map (eval p) (windowEquationFamily r l s)
    let z (j : Fin r) := p (.inl (some j))
    let Z : Fin (r+1) → ℂ := Fin.cons 1 z
    (map (eval p) (windowClearedEquation l s roots)).coeff (u.mapDomain some) =
      (∑ e : ExponentBox (r+1) l s, boundaryCoefficient P Z (exponent (l := l) (s := s) e) *
        ∏ j, ((e j.succ).val.choose (u j):ℂ)) *
      (∏ j, z j^(2*s)) * ∏ j, (z j)⁻¹^(u j) := by
  intro P z Z
  rw [windowSpatialCoefficient roots p units]
  apply congrArg (fun a : ℂ => a * ∏ j, (z j)⁻¹^(u j))
  let E := exponent (h := r+1) (l := l) (s := s)
  let hit (m : (Fin (r+1) ⊕ Fin (r+1)) →₀ ℕ) (e : ExponentBox (r+1) l s) :=
    ∀ i, (m (.inl i):ℤ)-2*m (.inr i) = E e i
  let moment (e : ExponentBox (r+1) l s) := ∏ j, ((e j.succ).val.choose (u j):ℂ)
  change _ = (∑ e, ((∏ i, Z i^E e i) * ∑ m ∈ P.support.filter (fun m => hit m e), P.coeff m) * moment e) * _
  simp only [sum_filter,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  obtain ⟨left,right⟩ := windowEquationFamilyDegree r l s p m hm
  have row (i : Fin (r+1)) : windowSpatialExponent m i + 2*m (.inr i) = m (.inl i)+2*s := by
    have := sum_erase_add univ (fun j => m (.inr j)) (mem_univ i)
    unfold windowSpatialExponent; omega
  have bound (i : Fin (r+1)) : windowSpatialExponent m i < l+2*s+1 := by
    have le := single_le_sum (f := fun j => m (.inl j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := row i; omega
  let e : ExponentBox (r+1) l s := fun i => ⟨_,bound i⟩
  have matchRow : hit m e := by
    intro i; change _ = (windowSpatialExponent m i:ℤ)-2*s
    have := row i; omega
  rw [sum_eq_single e]
  · simp only [ite_true,matchRow]
    have power (j : Fin r) : (z j)^(windowSpatialExponent m j.succ) =
        (Z j.succ)^E e j.succ * (z j)^(2*s) := by
      change _ = (z j)^E e j.succ * _
      rw [← zpow_natCast (z j) (2*s),← zpow_add₀ (units j)]
      change _ = (z j)^((windowSpatialExponent m j.succ:ℤ)-2*s+((2*s:ℕ):ℤ))
      simp
    change (P.coeff m * ∏ j, (z j)^windowSpatialExponent m j.succ) * _ = _
    simp_rw [power,prod_mul_distrib]
    rw [Fin.prod_univ_succ]
    simp only [Z,Fin.cons_zero,one_zpow,one_mul,Fin.cons_succ]
    dsimp only [moment,e]; ring
  · intro a _ ne
    have miss : ¬hit m a := by
      intro h; apply ne; funext i; apply Fin.ext
      have eqn := (h i).symm.trans (matchRow i)
      unfold E exponent at eqn; omega
    simp [miss]
  · simp

/-- For left-linear equations the boundary cannot disappear. A contact
bound on that boundary therefore survives in the actual spatial chart. -/
theorem leftLinearWindowContactJet {r s d : ℕ} (roots : Fin (r+1) → ℂ)
    (p : windowEquationParameters r 1 s → ℂ) (units : ∀ i : Fin r, p (.inl (some i)) ≠ 0)
    (nz : map (eval p) (windowEquationFamily r 1 s) ≠ 0)
    (contact : let P := map (eval p) (windowEquationFamily r 1 s)
      let Z : Fin (r+1) → ℂ := Fin.cons 1 (fun j => p (.inl (some j)))
      let A := fun e => boundaryCoefficient P Z (exponent (l := 1) (s := s) e)
      A ≠ 0 → HasJet (l := 1) (s := s) A d) :
    ∃ u : Fin r →₀ ℕ, (∑ j, u j) ≤ d ∧
      (map (eval p) (windowClearedEquation 1 s roots)).coeff (u.mapDomain some) ≠ 0 := by
  let P := map (eval p) (windowEquationFamily r 1 s)
  let Z : Fin (r+1) → ℂ := Fin.cons 1 (fun j => p (.inl (some j)))
  let A := fun e => boundaryCoefficient P Z (exponent (l := 1) (s := s) e)
  have an : A ≠ 0 := by
    obtain ⟨u,_,jet⟩ := leftLinearWindowSpatialJet roots p nz units
    intro zero; apply jet
    rw [windowSpatialBoundaryMoment roots p units u]
    change ((∑ e, A e * _) * _) * _ = 0
    simp [zero]
  have slice (e) (ne : A e ≠ 0) : (∑ i, exponent (l := 1) (s := s) e i) = (1:ℤ)-2*s := by
    by_contra bad; apply ne
    simpa [A,externalCoefficient,boundaryCoefficient] using
      windowLaurentSlice P (windowEquationFamilyDegree r 1 s p) Z 1 _ bad
  obtain ⟨b,deg,moment⟩ := projectiveWindowBoundaryJet A slice (contact an)
  let u := Finsupp.equivFunOnFinite.symm b
  refine ⟨u,deg,?_⟩
  rw [windowSpatialBoundaryMoment roots p units u]
  exact mul_ne_zero (mul_ne_zero moment (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (units j))))
    (prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (inv_ne_zero (units j))))

end
end SquareFreeQuintic
