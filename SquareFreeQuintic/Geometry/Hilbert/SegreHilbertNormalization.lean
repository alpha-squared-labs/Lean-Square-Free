/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.HilbertNormalization

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule
open scoped Pointwise
noncomputable section

/-- The degree-one coordinates of a Segre–Veronese ray, retaining words
as finite indices (distinct indices may evaluate to the same monomial). -/
def segreRayCoordinates {h : ℕ} {F : Type*} [CommMonoid F] (a b : Fin h → F) (p q : ℕ)
    (i : (Fin p → Fin h) × (Fin q → Fin h)) : F :=
  (∏ j, a (i.1 j))*(∏ j, b (i.2 j))

/-- Taking powers of the Segre–Veronese coordinate span gives the
actual bihomogeneous Hilbert function at every multiple of the ray. -/
theorem segreRayHilbert {h : ℕ} {F : Type*} [Field F] [Algebra ℂ F] (a b : Fin h → F) (p q M : ℕ) :
    biHilbert a b (p*M) (q*M) =
      Module.finrank ℂ ((span ℂ (Set.range (segreRayCoordinates a b p q)))^M : Submodule ℂ F) := by
  have words (v : Fin h → F) (k : ℕ) :
      Set.range (fun i : Fin k → Fin h => ∏ j, v (i j)) = (Set.range v)^k := by
    ext x
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,fun j => ⟨i j,rfl⟩,rfl⟩
    · rintro ⟨f,mem,rfl⟩
      choose i val using mem
      exact ⟨i,prod_congr rfl (fun j _ => val j)⟩
  have ran : Set.range (segreRayCoordinates a b p q) = (Set.range a)^p*(Set.range b)^q := by
    rw [← words,← words]
    ext x
    exact ⟨fun ⟨i,eqn⟩ => ⟨_,⟨i.1,rfl⟩,_,⟨i.2,rfl⟩,eqn⟩,
      fun ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,eqn⟩ => ⟨(i,j),eqn⟩⟩
  rw [biHilbert,biMonomialSpanPowers,ran,← span_mul_span,← span_pow,← span_pow,mul_pow,← pow_mul,← pow_mul]

/-- For a positive ray, the normalized Segre coordinates generate the
same field as the two original projective blocks. -/
theorem segreRayGenerated {h : ℕ} {F : Type*} [Field F] [Algebra ℂ F] (a b : Fin h → F) (o : Fin h)
    (base : a o=1 ∧ b o=1) (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    IntermediateField.adjoin ℂ (Set.range (segreRayCoordinates a b p q)) =
      IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b) := by
  classical
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact mul_mem (prod_mem fun j _ => IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i.1 j,rfl⟩))
      (prod_mem fun j _ => IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i.2 j,rfl⟩))
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> apply IntermediateField.subset_adjoin
    · refine ⟨(fun j => if j=⟨0,hp⟩ then i else o,fun _ => o),?_⟩
      simp [segreRayCoordinates,apply_ite a,base.1,base.2]
    · refine ⟨(fun _ => o,fun j => if j=⟨0,hq⟩ then i else o),?_⟩
      simp [segreRayCoordinates,apply_ite b,base.1,base.2]

/-- Lower bound in the precise Hilbert space used on a positive
bidegree ray; the projection coordinates are linear sections of
this embedding, and e is its normalization field extension degree. -/
theorem segreNormalizationLower {F : Type*} [Field F] [Algebra ℂ F] {h r : ℕ}
    (a b : Fin h → F) (o : Fin h) (base : a o=1 ∧ b o=1)
    (gen : IntermediateField.adjoin ℂ (Set.range a ∪ Set.range b) = ⊤)
    (p q : ℕ) (hp : 0<p) (hq : 0<q) (E : IntermediateField ℂ F) [FiniteDimensional E F]
    (y : Fin r → E) (ind : AlgebraicIndependent ℂ y)
    (linear : ∀ i, (y i:F) ∈ span ℂ (Set.range (segreRayCoordinates a b p q))) (M : ℕ)
    (large : Module.finrank E F ≤ M) : let e := Module.finrank E F
    e*(M-e+1+r).choose r ≤ biHilbert a b (p*M) (q*M) := by
  intro e
  let v := segreRayCoordinates a b p q
  have generated : IntermediateField.adjoin ℂ (Set.range v) = ⊤ := (segreRayGenerated a b o base p q hp hq).trans gen
  let T := IntermediateField.adjoin E (Set.range v)
  have incl : IntermediateField.adjoin ℂ (Set.range v) ≤ T.restrictScalars ℂ :=
    IntermediateField.adjoin_le_iff.mpr fun _ mem => IntermediateField.subset_adjoin E _ mem
  rw [generated] at incl
  have top : T = ⊤ := top_unique fun u _ => incl (show u ∈ ⊤ from trivial)
  rw [segreRayHilbert]
  exact normalizationHilbertLower v (fun _ => o,fun _ => o) (by simp [v,segreRayCoordinates,base.1,base.2])
    E top y ind linear M large

end
end SquareFreeQuintic
