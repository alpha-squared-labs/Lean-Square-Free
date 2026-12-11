/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbert
import Mathlib.Tactic

/-! The ideal of bounded-degree coefficient limits and its filtration. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ

/-- Polynomials obtained as coefficientwise limits of equations of uniformly bounded
degree along the given sequence. The bound may depend on the limiting polynomial. -/
def fibreCentreCoefficientIdeal (I : ℕ → Ideal A) : Ideal A where
  carrier := {P | ∃ (b : ℕ) (F : ℕ → A), (∀ n,F n∈I n ∧ (F n).totalDegree≤b) ∧
    ∀ s,Tendsto (fun n => (F n).coeff s) atTop (𝓝 (P.coeff s))}
  zero_mem' := ⟨0,fun _ => 0,fun n => ⟨(I n).zero_mem,by simp⟩,fun _ => tendsto_const_nhds⟩
  add_mem' := by
    rintro p q ⟨a,F,hf,cf⟩ ⟨b,G,hg,cg⟩
    refine ⟨max a b,fun n => F n+G n,fun n => ⟨(I n).add_mem (hf n).1 (hg n).1,
      (totalDegree_add ..).trans (max_le_max (hf n).2 (hg n).2)⟩,?_⟩
    intro s
    simpa using (cf s).add (cg s)
  smul_mem' := by
    rintro r p ⟨b,F,hf,cf⟩
    refine ⟨r.totalDegree+b,fun n => r*F n,fun n => ⟨(I n).mul_mem_left r (hf n).1,
      (totalDegree_mul ..).trans (Nat.add_le_add_left (hf n).2 _)⟩,?_⟩
    intro s
    simp only [smul_eq_mul,coeff_mul]
    apply tendsto_finsetSum
    intro m _
    exact tendsto_const_nhds.mul (cf m.2)

private theorem componentLimit {F : ℕ → A} {p : A}
    (conv : ∀ s,Tendsto (fun n => (F n).coeff s) atTop (𝓝 (p.coeff s))) (j : ℕ) (s : Fin 5 →₀ ℕ) :
    Tendsto (fun n => (homogeneousComponent j (F n)).coeff s) atTop (𝓝 ((homogeneousComponent j p).coeff s)) := by
  simp only [coeff_homogeneousComponent]
  split_ifs <;> first | exact conv s | exact tendsto_const_nhds

/-- The bounded coefficient limit of homogeneous ideals is homogeneous. -/
theorem fibreCentreCoefficientIdealHomogeneous (I : ℕ → Ideal A)
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) :
    ∀ p∈fibreCentreCoefficientIdeal I, ∀ j,homogeneousComponent j p∈fibreCentreCoefficientIdeal I := by
  rintro p ⟨_,F,hf,conv⟩ j
  exact ⟨j,fun n => homogeneousComponent j (F n),fun n => ⟨hom n _ (hf n).1 j,
    (homogeneousComponent_isHomogeneous j _).totalDegree_le⟩,componentLimit conv j⟩

private def truncate (b : ℕ) (p : A) := ∑ j∈range (b+1),homogeneousComponent j p

private theorem coeffTruncate (b : ℕ) (p : A) (s : Fin 5 →₀ ℕ) :
    (truncate b p).coeff s=if s.degree≤b then p.coeff s else 0 := by
  classical
  simp [truncate,coeff_homogeneousComponent]

/-- In a homogeneous family, an equation in the limit of degree at most b
can already be approximated inside that very same cutoff. -/
theorem fibreCentreCoefficientIdealCutoff (I : ℕ → Ideal A)
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n) {p : A} {b : ℕ} (deg : p.totalDegree≤b) :
    p∈fibreCentreCoefficientIdeal I ↔ ∃ F : ℕ → A,(∀ n,F n∈I n ∧ (F n).totalDegree≤b) ∧
      ∀ s,Tendsto (fun n => (F n).coeff s) atTop (𝓝 (p.coeff s)) := by
  constructor
  · rintro ⟨_,F,hf,conv⟩
    refine ⟨fun n => truncate b (F n),fun n => ⟨(I n).sum_mem (fun j _ => hom n _ (hf n).1 j),
      totalDegree_finsetSum_le (fun j hj => (homogeneousComponent_isHomogeneous j _).totalDegree_le.trans
        (Nat.le_of_lt_succ (mem_range.mp hj)))⟩,?_⟩
    intro s
    simp only [coeffTruncate]
    split_ifs with h
    · exact conv s
    · have zero : p.coeff s=0 := by
        by_contra nz
        exact h ((le_totalDegree (mem_support_iff.mpr nz)).trans deg)
      rw [zero]; exact tendsto_const_nhds
  · rintro ⟨F,hf,conv⟩
    exact ⟨b,F,hf,conv⟩

end
end SquareFreeQuintic
