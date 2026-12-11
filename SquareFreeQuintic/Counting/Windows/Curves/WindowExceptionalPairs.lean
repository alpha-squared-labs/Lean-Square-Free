/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurveEndpointCounts
import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.HighDegree

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset Polynomial
open scoped NumberField
noncomputable section

/-- For any selected inputs in the monic normalization n ↦ a n,
the original dyadic prime-square pairs above them have multiplicity at
most six per input, uniformly in P ≥ X, the multiplier and the set. -/
theorem windowPairsOverInputs (F : IntPoly) (hf : IrreducibleQuintic F) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P → ∀ a : ℕ, 0 < a → ∀ S : Set ℕ, S.Finite →
      let pairs := {u : ℕ × ℕ | u ∈ divisionPairs F X (fun p => P ≤ (p:ℝ) ∧ (p:ℝ)<2*P) ∧ a*u.1 ∈ S}
      pairs.Finite ∧ pairs.ncard ≤ 6*S.ncard := by
  classical
  have deg : 2 ≤ F.natDegree := by rw [hf.1]; decide
  filter_upwards [primeDivisorsPerInput F hf.2 deg,eventually_gt_atTop (0:ℝ)] with X many hX P lower a pos S finite
  let ns := (Finset.Iic ⌊2*X⌋₊).filter (fun n => a*n ∈ S)
  have cardNs : ns.card ≤ S.ncard := by
    rw [Set.ncard_eq_toFinset_card S finite]
    apply card_le_card_of_injOn (fun n => a*n)
    · intro n hn; exact finite.mem_toFinset.mpr (mem_filter.mp hn).2
    · intro n _ m _ eq; exact (Nat.mul_right_inj pos.ne').mp eq
  let primes := fun n : ℕ => (F.eval (n:ℤ)).natAbs.primeFactors.filter (fun p : ℕ => X ≤ (p:ℝ))
  let cover := ns.biUnion (fun n => (primes n).image (Prod.mk n))
  let pairs := {u : ℕ × ℕ | u ∈ divisionPairs F X (fun p => P ≤ (p:ℝ) ∧ (p:ℝ)<2*P) ∧ a*u.1 ∈ S}
  have sub : pairs ⊆ (cover : Set (ℕ × ℕ)) := by
    rintro ⟨n,p⟩ ⟨⟨_,hn,hp,range,dvd⟩,mem⟩
    have nz := OAI.QuarticPowerFree.rational_irreducible_eval_ne_zero F hf.2 deg n
    have divides := (dvd_pow_self (p:ℤ) two_ne_zero).trans dvd
    have prime : p ∈ primes n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,by simpa using Int.natAbs_dvd_natAbs.mpr divides,Int.natAbs_ne_zero.mpr nz⟩,lower.trans range.1⟩
    exact mem_biUnion.mpr ⟨n,mem_filter.mpr ⟨mem_Iic.mpr (Nat.le_floor hn),mem⟩,mem_image_of_mem _ prime⟩
  have count : cover.card ≤ ns.card*6 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _n ∈ ns, 6 := by
        apply sum_le_sum
        intro n hn
        apply card_image_le.trans
        simpa only [hf.1] using many n ((Nat.le_floor_iff (by positivity)).mp (mem_Iic.mp (mem_filter.mp hn).1))
      _ = _ := by simp
  exact ⟨cover.finite_toSet.subset sub,(Set.ncard_le_ncard sub cover.finite_toSet).trans
    ((Set.ncard_coe_finset _).le.trans (count.trans (by simpa [mul_comm] using Nat.mul_le_mul_right 6 cardNs)))⟩

/-- Given the global input estimate, all exceptional pairs cost O(X^(1/6))
outside the tree, with one constant for all windows P ≥ X. The positive
multiplier a transports the original input to the monic model. -/
theorem windowExceptionalPairsOfInputs (F : IntPoly) (hf : IrreducibleQuintic F)
    {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m a : ℕ) (ha : 0 < a) (A C : ℝ)
    (inputs : ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℝ in atTop,
      ((exceptionalCurveInputs f θ σ μ m A C X).ncard:ℝ) ≤ D*X^(1/6:ℝ)) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      let pairs := {u : ℕ × ℕ | u ∈ divisionPairs F X (fun p => P ≤ (p:ℝ) ∧ (p:ℝ)<2*P) ∧
        a*u.1 ∈ exceptionalCurveInputs f θ σ μ m A C X}
      pairs.Finite ∧ (pairs.ncard:ℝ) ≤ D*X^(1/6:ℝ) := by
  obtain ⟨D,hD,bound⟩ := inputs
  refine ⟨6*D,by positivity,?_⟩
  filter_upwards [bound,windowPairsOverInputs F hf] with X small many P hp
  obtain ⟨finite,le⟩ := many P hp a ha _ (exceptionalCurveInputsFinite f θ σ μ m A C X)
  refine ⟨finite,?_⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr le).trans (by push_cast; linarith)

/-- The leaf-cover inequality in the original segment count. After removing
the exceptional inputs, only the remaining pairs have to be covered by the tree. -/
theorem windowSegmentOfOrdinaryPairs (F : IntPoly) (hf : IrreducibleQuintic F)
    {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m a : ℕ) (ha : 0 < a) (A C : ℝ)
    (inputs : ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℝ in atTop,
      ((exceptionalCurveInputs f θ σ μ m A C X).ncard:ℝ) ≤ D*X^(1/6:ℝ)) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X ≤ P →
      let ordinary := {u : ℕ × ℕ | u ∈ divisionPairs F X (fun p => P ≤ (p:ℝ) ∧ (p:ℝ)<2*P) ∧
        a*u.1 ∉ exceptionalCurveInputs f θ σ μ m A C X}
      (segmentCount F X P:ℝ) ≤ D*X^(1/6:ℝ)+ordinary.ncard := by
  obtain ⟨D,hD,bound⟩ := windowExceptionalPairsOfInputs F hf f θ σ μ m a ha A C inputs
  refine ⟨D,hD,?_⟩
  filter_upwards [bound] with X current P hp
  let pairs := divisionPairs F X (fun p => P ≤ (p:ℝ) ∧ (p:ℝ)<2*P)
  let exceptional := fun u : ℕ × ℕ => a*u.1 ∈ exceptionalCurveInputs f θ σ μ m A C X
  have split : pairs = {u | u ∈ pairs ∧ exceptional u} ∪ {u | u ∈ pairs ∧ ¬exceptional u} := by
    ext u
    by_cases h : exceptional u <;> simp [h]
  have count := Set.ncard_union_le {u | u ∈ pairs ∧ exceptional u} {u | u ∈ pairs ∧ ¬exceptional u}
  rw [← split] at count
  change (pairs.ncard:ℝ) ≤ D*X^(1/6:ℝ)+({u | u ∈ pairs ∧ ¬exceptional u} : Set _).ncard
  have small : (({u | u ∈ pairs ∧ exceptional u} : Set _).ncard:ℝ) ≤ D*X^(1/6:ℝ) := (current P hp).2
  exact (Nat.cast_le.mpr count).trans (by push_cast; linarith)

/-- The exceptional-pair removal with its sextic input
estimate supplied by the original geometric curve
theorem. A common constant works in every prime segment. -/
theorem windowSinglePoleSegment (F : IntPoly) (hf : IrreducibleQuintic F)
    {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m a : ℕ) (hμ : 0 < μ) (hm : 0 < m) (ha : 0 < a)
    (A C : ℝ) (hA : 1≤A) (hC : 0<C) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
      let pairs := divisionPairs F X (fun p => P≤(p:ℝ) ∧ (p:ℝ)<2*P)
      let inputs := exceptionalCurveInputs f θ σ μ m A C X
      let exceptional := {u : ℕ×ℕ | u∈pairs ∧ a*u.1∈inputs}
      let ordinary := {u : ℕ×ℕ | u∈pairs ∧ a*u.1∉inputs}
      exceptional.Finite ∧ (exceptional.ncard:ℝ)≤B*X^(1/6:ℝ) ∧
        (segmentCount F X P:ℝ)≤B*X^(1/6:ℝ)+ordinary.ncard := by
  have bound := degreeSixExceptionalInputs f θ model σ μ m hμ hm A C hA hC
  obtain ⟨B,b,ex⟩ := windowExceptionalPairsOfInputs F hf f θ σ μ m a ha A C bound
  obtain ⟨D,_,rest⟩ := windowSegmentOfOrdinaryPairs F hf f θ σ μ m a ha A C bound
  refine ⟨max B D,b.trans_le (le_max_left ..),?_⟩
  filter_upwards [ex,rest,eventually_ge_atTop (0:ℝ)] with X h₁ h₂ hx P hp
  have pos := Real.rpow_nonneg hx (1/6:ℝ)
  exact ⟨(h₁ P hp).1,(h₁ P hp).2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos),
    (h₂ P hp).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right ..) pos) le_rfl)⟩

end
end SquareFreeQuintic
