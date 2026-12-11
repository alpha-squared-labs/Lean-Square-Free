/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Patches.PatchClassCount
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.ResidueBounds

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial OAI.QuarticPowerFree
noncomputable section
open scoped Classical

/-- Distinct residue tuples on a fixed parent patch. Each point may have a
different set of at most b exceptional primes. Repeated representatives of a
projective direction contribute just one tuple. -/
theorem patchBlockClassCount {ι α : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    [prime : ∀ i, Fact (p i).Prime] (s : Finset α) (dir : α → PrimitiveGridBlock × PrimitiveGridBlock)
    (v : α → ℤ) (M D r k b : ℕ) (hM : 1 ≤ M) (upper : ∀ i, p i ≤ M)
    (vars : (Fin r ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4)) (axis₁ axis₂ : Fin 5)
    (G : ∀ i, Fin k → MvPolynomial (Fin r ⊕ Fin k) (ZMod (p i)))
    (deg : ∀ i j, (G i j).totalDegree ≤ D)
    (chart : ∀ u ∈ s, ∀ i, ¬ (p i : ℤ) ∣ v u →
      gridResidueVector (p i) (dir u).1 axis₁ ≠ 0 ∧ gridResidueVector (p i) (dir u).2 axis₂ ≠ 0 ∧
      let z := residuePatchChart (p i) vars axis₁ axis₂ (dir u)
      (∀ j, eval z (G i j) = 0) ∧ (Matrix.of fun j l => eval z (pderiv (Sum.inr l) (G i j))).det ≠ 0)
    (regular : ∀ u ∈ s, (univ.filter (fun i => (p i : ℤ) ∣ v u)).card ≤ b) :
    (s.image (fun u i => pairedResidueLabel (p i) (dir u))).card ≤
      2^Fintype.card ι * ((D+1)^k)^Fintype.card ι * (2*M)^(r*Fintype.card ι+8*b) := by
  classical
  let V (i : ι) := Projectivization (ZMod (p i)) (Fin 5 → ZMod (p i))
  let (i : ι) : Fintype (V i) := Fintype.ofFinite _
  let points (i : ι) := (s.filter (fun u => ¬ (p i : ℤ) ∣ v u)).image dir
  let labels (i : ι) : Finset (V i × V i) := (points i).image (pairedResidueLabel (p i))
  have all (i : ι) : Fintype.card (V i × V i) ≤ (2*M)^8 := by
    have card : Fintype.card (V i) = ∑ j ∈ range 5, (p i)^j := by
      simpa [V] using Projectivization.card_of_finrank (ZMod (p i)) (Fin 5 → ZMod (p i)) (n := 5) (by simp)
    rw [Fintype.card_prod,card,← pow_two]
    calc
      _ ≤ 25*(p i)^8 := (ambientPatchClassCount (p i) ∅).2
      _ ≤ 2^8*M^8 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (upper i) _)
      _ = _ := (mul_pow ..).symm
  have good (i : ι) : (labels i).card ≤ (D+1)^k*(2*M)^r := by
    have valid (x) (hx : x ∈ points i) :
        gridResidueVector (p i) x.1 axis₁ ≠ 0 ∧ gridResidueVector (p i) x.2 axis₂ ≠ 0 ∧
        let z := residuePatchChart (p i) vars axis₁ axis₂ x
        (∀ j, eval z (G i j) = 0) ∧ (Matrix.of fun j l => eval z (pderiv (Sum.inr l) (G i j))).det ≠ 0 := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact chart u (mem_filter.mp hu).1 i (mem_filter.mp hu).2
    have count := smoothPatchClassCount (p i) (points i) vars axis₁ axis₂
      (fun x hx => ⟨(valid x hx).1,(valid x hx).2.1⟩) D (G i) (deg i)
      (fun x hx => (valid x hx).2.2.1) (fun x hx => (valid x hx).2.2.2)
    exact count.trans (by rw [mul_comm]; gcongr; have := upper i; omega)
  apply le_trans _ (card_regular_residue_tuples labels ((D+1)^k) (2*M) r 8 b (one_le_pow₀ (by omega)) (by omega) all good)
  apply card_le_card
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  apply mem_filter.mpr
  refine ⟨mem_univ _, (card_le_card ?_).trans (regular u hu)⟩
  apply monotone_filter_right
  intro i _ missing
  by_contra nondiv
  apply missing
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hu,nondiv⟩))

/-- The mixed good/bad tuple allowance gives the exponent
(a+2γ)(r+8κ). Here L bounds the number of primes before X varies. -/
theorem patchBlockPowerCost (A r L : ℕ) (hA : 1 ≤ A) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X ζ a γ κ : ℝ) (n b M : ℕ),
      1 ≤ X → 0 ≤ ζ → 0 ≤ κ → κ ≤ 1 → n ≤ L → (b : ℝ) ≤ κ*n →
      ζ*n ≤ a+2*γ → (M : ℝ) ≤ C*X^ζ →
      ((2^n*A^n*(2*M)^(r*n+8*b) : ℕ) : ℝ) ≤ K*X^((a+2*γ)*(r+8*κ)) := by
  let K := (2 : ℝ)^L * (A : ℝ)^L * (2*C)^((r+8)*L)
  have Apos : 0 < (A : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hA)
  have Cpos := zero_lt_one.trans_le hC
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro X ζ a γ κ n b M hX hζ hκ κle size bad width prime
  let e := r*n+8*b
  have ble : b ≤ n := by
    exact_mod_cast bad.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) κle)
  have esize : e ≤ (r+8)*L := by
    dsimp [e]; rw [add_mul]; gcongr; omega
  have exponent : ζ*(e : ℝ) ≤ (a+2*γ)*(r+8*κ) := calc
    _ ≤ ζ*((r : ℝ)*n + 8*(κ*n)) := by dsimp [e]; push_cast; gcongr
    _ = (ζ*n)*(r+8*κ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right width (by positivity)
  change ((2^n*A^n*(2*M)^e : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ (2 : ℝ)^n * (A : ℝ)^n * ((2*C)*X^ζ)^e := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = ((2 : ℝ)^n * (A : ℝ)^n * (2*C)^e) * X^(ζ*(e : ℝ)) := by
      rw [mul_pow,Real.rpow_mul_natCast (zero_le_one.trans hX)]; ring
    _ ≤ _ := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hX exponent) (by positivity) (by dsimp [K]; positivity)
      exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) size)
        (pow_le_pow_right₀ (by exact_mod_cast hA) size) (by positivity) (by positivity))
        (pow_le_pow_right₀ (by linarith) esize) (by positivity) (by positivity)

end
end SquareFreeQuintic
