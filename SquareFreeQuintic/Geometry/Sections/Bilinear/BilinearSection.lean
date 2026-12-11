/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Sections.Bilinear.BilinearPencil
public import SquareFreeQuintic.Geometry.Sections.MovingBoundary
import Mathlib.Tactic

/-! The coefficient matrix of an actual bilinear section. The first index
is the row of the b-coordinate and the second its a-coordinate. -/

@[expose] public section
namespace SquareFreeQuintic
noncomputable section

def bilinearMonomial {h : ℕ} (p : Fin h × Fin h) : (Fin h ⊕ Fin h) →₀ ℕ :=
  Finsupp.single (.inr p.1) 1 + Finsupp.single (.inl p.2) 1

def bilinearSectionCoefficient {h : ℕ} (P : BiPoly h) (p : Fin h × Fin h) : ℂ :=
  P.coeff (bilinearMonomial p)

private theorem bilinearMonomialInjective {h : ℕ} : Function.Injective (@bilinearMonomial h) := by
  intro p q he
  have hb := DFunLike.congr_fun he (.inr p.1)
  have ha := DFunLike.congr_fun he (.inl p.2)
  apply Prod.ext
  · by_contra ne
    simp [bilinearMonomial,Ne.symm ne] at hb
  · by_contra ne
    simp [bilinearMonomial,Ne.symm ne] at ha

private theorem bilinearMonomialOfSupport {h : ℕ} (P : BiPoly h) (hp : bidegree P 1 1)
    (m) (hm : m ∈ P.support) : ∃ p, m = bilinearMonomial p := by
  classical
  have choose (g : Fin h → ℕ) (sum : ∑ i, g i = 1) : ∃ i, ∀ j, g j = if i = j then 1 else 0 := by
    let d := Finsupp.equivFunOnFinite.symm g
    obtain ⟨i,h⟩ := (Finsupp.sum_eq_one_iff d).mp (by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact sum)
    exact ⟨i,fun j => by simpa [d,Finsupp.single_apply] using DFunLike.congr_fun h j⟩
  obtain ⟨i,hi⟩ := choose _ (hp m hm).2
  obtain ⟨j,hj⟩ := choose _ (hp m hm).1
  refine ⟨(i,j),?_⟩
  ext (k|k) <;> simp [bilinearMonomial,Finsupp.single_apply,hi,hj]

/-- The bihomogeneous degree condition recovers the full row-by-column
matrix, including its diagonal and zero entries. -/
theorem bilinearSectionExpansion {h : ℕ} (P : BiPoly h) (hp : bidegree P 1 1) :
    P = ∑ p : Fin h × Fin h, MvPolynomial.C (bilinearSectionCoefficient P p) *
      MvPolynomial.X (.inl p.2) * MvPolynomial.X (.inr p.1) := by
  classical
  have term (p : Fin h × Fin h) (w : ℂ) :
      MvPolynomial.C w * MvPolynomial.X (.inl p.2) * MvPolynomial.X (.inr p.1) =
        MvPolynomial.monomial (bilinearMonomial p) w := by
    simp [MvPolynomial.X,MvPolynomial.C_mul_monomial,bilinearMonomial,add_comm]
  simp_rw [term]
  ext m
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases found : ∃ p, m = bilinearMonomial p
  · obtain ⟨p,rfl⟩ := found
    simp [bilinearMonomialInjective.eq_iff,bilinearSectionCoefficient]
  · have hm : m ∉ P.support := fun hm => found (bilinearMonomialOfSupport P hp m hm)
    have miss (p : Fin h × Fin h) : bilinearMonomial p ≠ m := fun e => found ⟨p,e.symm⟩
    simp [miss,MvPolynomial.notMem_support_iff.mp hm]

/-- Positions of 1, x and β when the added direction y has position 1. -/
def bilinearShared : Fin 3 → Fin 4 := ![2,0,3]

/-- The four Laurent rows in descending y-degree. -/
structure BilinearChartRows where
  incoming : Fin 3 → ℂ
  shared : Fin 3 × Fin 3 → ℂ
  diagonal : ℂ
  outgoing : Fin 3 → ℂ

def bilinearSectionRows (P : BiPoly 4) (q : Fin 4 → ℂ) : BilinearChartRows where
  incoming i := q (bilinearShared i) * bilinearSectionCoefficient P (bilinearShared i,1)
  shared p := q (bilinearShared p.1) * bilinearSectionCoefficient P (bilinearShared p.1,bilinearShared p.2)
  diagonal := q 1 * bilinearSectionCoefficient P (1,1)
  outgoing i := q 1 * bilinearSectionCoefficient P (1,bilinearShared i)

/-- All terms of a chart lie in the two-by-two block of one shared
index and the added index. The y-linear diagonal coefficient is unrestricted. -/
def bilinearPairSupport (w : BilinearChartRows) : Prop :=
  ∃ k, (∀ i ≠ k, w.incoming i = 0 ∧ w.outgoing i = 0) ∧ ∀ p ≠ (k,k), w.shared p = 0

/-- A bilinear section supported on two indices is
the sum of the four corresponding matrix terms. -/
theorem bilinearSectionRestrictPair {h : ℕ} (P : BiPoly h) (hp : bidegree P 1 1) (i j : Fin h)
    (ne : i ≠ j) (vanish : ∀ r s, ¬ ((r = i ∨ r = j) ∧ (s = i ∨ s = j)) →
      bilinearSectionCoefficient P (r,s) = 0) :
    let term (r s : Fin h) := MvPolynomial.C (bilinearSectionCoefficient P (r,s)) *
      MvPolynomial.X (.inl s) * MvPolynomial.X (.inr r)
    P = term i i + term i j + term j i + term j j := by
  classical
  intro term
  let S : Finset (Fin h) := {i,j}
  have row := bilinearSectionExpansion P hp
  change P = ∑ p : Fin h × Fin h, term p.1 p.2 at row
  rw [row]
  have restrict : (∑ p : Fin h × Fin h, term p.1 p.2) = ∑ p ∈ S ×ˢ S, term p.1 p.2 := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro p _ out
    have off : ¬ ((p.1 = i ∨ p.1 = j) ∧ (p.2 = i ∨ p.2 = j)) := by simpa [S] using out
    simp [term,vanish _ _ off]
  rw [restrict,Finset.sum_product]
  simp [S,ne,add_assoc]

/-- The nonzero external row weights preserve the support of the original
section. Only the four indicated matrix entries remain in a two-index chart. -/
theorem bilinearPairSection (P : BiPoly 4) (hp : bidegree P 1 1) (q : Fin 4 → ℂ)
    (hq : ∀ i, q i ≠ 0) (pair : bilinearPairSupport (bilinearSectionRows P q)) :
    ∃ i : Fin 4, i ≠ 1 ∧
      let term (j k : Fin 4) := MvPolynomial.C (bilinearSectionCoefficient P (j,k)) *
        MvPolynomial.X (.inl k) * MvPolynomial.X (.inr j)
      P = term i i + term i 1 + term 1 i + term 1 1 := by
  classical
  obtain ⟨k,edges,inside⟩ := pair
  let i := bilinearShared k
  have ne1 (t : Fin 3) : bilinearShared t ≠ 1 := by fin_cases t <;> decide
  have cover (s : Fin 4) : s = 1 ∨ ∃ t : Fin 3, s = bilinearShared t := by
    have H : ∀ s : Fin 4, s = 1 ∨ ∃ t : Fin 3, s = bilinearShared t := by decide
    exact H s
  have vanish (j l : Fin 4) (off : ¬ ((j = i ∨ j = 1) ∧ (l = i ∨ l = 1))) :
      bilinearSectionCoefficient P (j,l) = 0 := by
    rcases cover j with rfl | ⟨s,rfl⟩ <;> rcases cover l with rfl | ⟨t,rfl⟩
    · exact False.elim (off ⟨Or.inr rfl,Or.inr rfl⟩)
    · have dif : t ≠ k := fun e => off ⟨Or.inr rfl,Or.inl (congrArg _ e)⟩
      exact (mul_eq_zero.mp (edges t dif).2).resolve_left (hq _)
    · have dif : s ≠ k := fun e => off ⟨Or.inl (congrArg _ e),Or.inr rfl⟩
      exact (mul_eq_zero.mp (edges s dif).1).resolve_left (hq _)
    · have dif : (s,t) ≠ (k,k) := by
        rintro e
        exact off ⟨Or.inl (congrArg bilinearShared (Prod.mk.inj e).1),
          Or.inl (congrArg bilinearShared (Prod.mk.inj e).2)⟩
      exact (mul_eq_zero.mp (inside (s,t) dif)).resolve_left (hq _)
  exact ⟨i,ne1 k,bilinearSectionRestrictPair P hp i 1 (ne1 k) vanish⟩

end
end SquareFreeQuintic
