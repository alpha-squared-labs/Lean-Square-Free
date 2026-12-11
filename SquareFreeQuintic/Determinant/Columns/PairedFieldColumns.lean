/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Hilbert.SegreHilbertNormalization
public import SquareFreeQuintic.Geometry

@[expose] public section
namespace SquareFreeQuintic
open Finset Submodule
open scoped Pointwise
noncomputable section

/-- If the paired field has index at least k, one fixed set of k full-coordinate
monomials of bidegree (k−1,k−1) is independent over that field. Only k
and the number of coordinates determine the menu of possible multipliers. -/
theorem pairedFieldMonomials {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (I : Fin (r+1) ↪ Fin 5) (hd : Algebra.trdeg ℂ K = r)
    (ha : Algebra.trdeg ℂ (blockField D.a) = r) (k : ℕ) (degree : k ≤ Module.finrank (pairedField D I) K) :
    ∃ u v : Fin k → Fin (k-1) → Fin 5, LinearIndependent (pairedField D I)
      (fun j => (∏ t, D.a (u j t))*(∏ t, D.b (v j t))) := by
  classical
  let E := pairedField D I
  let : FiniteDimensional E K := pairedProjectionFinite D r I hd ha
  let x := segreRayCoordinates D.a D.b 1 1
  have base := (segreRayGenerated D.a D.b 0 D.normalized 1 1 one_pos one_pos).trans D.generated
  let T := IntermediateField.adjoin E (Set.range x)
  have inc : IntermediateField.adjoin ℂ (Set.range x) ≤ T.restrictScalars ℂ :=
    IntermediateField.adjoin_le_iff.mpr fun _ mem => IntermediateField.subset_adjoin E _ mem
  change IntermediateField.adjoin ℂ (Set.range x) = ⊤ at base
  rw [base] at inc
  have all : T = ⊤ := top_unique fun z _ => inc (show z ∈ ⊤ from trivial)
  obtain ⟨m,ind,mem⟩ := normalizationIndependentWords x (fun _ => 0,fun _ => 0)
    (by simp [x,segreRayCoordinates,D.normalized.1,D.normalized.2]) all k degree
  choose f belongs prod using fun j => Set.mem_pow_iff_prod.mp (mem j)
  choose g val using belongs
  refine ⟨fun j t => (g j t).1 0,fun j t => (g j t).2 0,?_⟩
  convert ind using 1
  funext j
  rw [← prod j,← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  simpa [x,segreRayCoordinates] using val j t

private theorem pairedSectionScaled {K : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {h : ℕ} (I : Fin h ↪ Fin 5) (o : Fin h) (A B : ℕ) {z : K}
    (hz : z ∈ span ℂ (biMonomialValues (D.a ∘ I) (D.b ∘ I) A B)) :
    ∃ x : pairedField D I, D.a (I o)^A*D.b (I o)^B*(x:K) = z := by
  let E := pairedField D I
  let a (i : Fin h) : E := ⟨D.a (I i)/D.a (I o),IntermediateField.subset_adjoin ℂ _ (Or.inl ⟨i,o,rfl⟩)⟩
  let b (i : Fin h) : E := ⟨D.b (I i)/D.b (I o),IntermediateField.subset_adjoin ℂ _ (Or.inr ⟨i,o,rfl⟩)⟩
  let c := D.a (I o)^A*D.b (I o)^B
  let f := (LinearMap.mulLeft ℂ c).comp E.val.toLinearMap
  change z ∈ LinearMap.range f
  refine span_le.mpr ?_ hz
  rintro z ⟨u,v,hu,hv,rfl⟩
  refine ⟨∏ i, a i^u i*b i^v i,?_⟩
  change c*(∏ i, a i^u i*b i^v i : E).val = _
  have left (i) : D.a (I o)*(a i : K) = D.a (I i) := by
    exact mul_div_cancel₀ _ (D.unitCoords _).1
  have right (i) : D.b (I o)*(b i : K) = D.b (I i) := by
    exact mul_div_cancel₀ _ (D.unitCoords _).2
  simp only [IntermediateField.coe_prod,IntermediateField.coe_mul,IntermediateField.coe_pow,Function.comp_apply]
  calc
    _ = (∏ i, D.a (I o)^u i*D.b (I o)^v i)*(∏ i, (a i:K)^u i*(b i:K)^v i) := by
      congr 1
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hu,hv]
    _ = _ := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [mul_mul_mul_comm,← mul_pow,← mul_pow,left,right]

/-- All independent columns of the same image bidegree can be multiplied
by the same k monomials. Their k copies are independent over ℂ on the
original branch, even when the chosen axes are not normalized to one. -/
theorem pairedFieldIndependentColumns {K σ : Type*} [Field K] [Algebra ℂ K] (D : Branch K)
    {r : ℕ} (I : Fin (r+1) ↪ Fin 5) (hd : Algebra.trdeg ℂ K = r)
    (ha : Algebra.trdeg ℂ (blockField D.a) = r) (k : ℕ) (degree : k ≤ Module.finrank (pairedField D I) K) :
    ∃ u v : Fin k → Fin (k-1) → Fin 5, ∀ (A B : ℕ) (s : σ → K),
      LinearIndependent ℂ s → (∀ i, s i ∈ span ℂ (biMonomialValues (D.a ∘ I) (D.b ∘ I) A B)) →
      LinearIndependent ℂ (fun p : σ × Fin k => s p.1*((∏ t, D.a (u p.2 t))*(∏ t, D.b (v p.2 t)))) := by
  classical
  obtain ⟨u,v,ind⟩ := pairedFieldMonomials D I hd ha k degree
  refine ⟨u,v,?_⟩
  intro A B s independent mem
  let E := pairedField D I
  let c := D.a (I 0)^A*D.b (I 0)^B
  have cn : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (D.unitCoords _).1) (pow_ne_zero _ (D.unitCoords _).2)
  let f := LinearMap.mulLeft ℂ c
  choose x val using fun i => pairedSectionScaled D I 0 A B (mem i)
  have normalized : LinearIndependent ℂ x := by
    apply LinearIndependent.of_comp (f.comp E.val.toLinearMap)
    convert independent using 1
    exact funext val
  have boosted := (linearIndependent_smul normalized ind).map' f
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ cn))
  convert boosted using 1
  funext p
  change s p.1*_ = c*((x p.1:K)*_)
  rw [← val p.1]
  simp only [c,mul_assoc]

end
end SquareFreeQuintic
