/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.PatchPath
public import SquareFreeQuintic.External.OAI.NumberTheory.PowerFree.DegreeSchedules

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {K ι σ : Type*} [Field K] {d r : ℕ}

def patchBlockKernel (D : GridPatchPlan K ι σ d) (u : D.box) (i : ℕ)
    (s : GridPatchState K σ d) (A : Fin r → Finset ℕ) :=
  patchClassKernel D u.val i s (cumulativeBlockPrimes A i)

/-- States of one point in the fixed box under all jointly chosen blocks. -/
def patchBlockPath (D : GridPatchPlan K ι σ d) (start : D.box → GridPatchState K σ d)
    (A : Fin r → Finset ℕ) (u : D.box) :=
  adaptiveStates (patchBlockKernel D u) (patchResidueNext D u.val) r 0 (start u) A

private theorem regular_in_pools (D : GridPatchPlan K ι σ d) (start : D.box → GridPatchState K σ d)
    (minor : D.box → GridPatchState K σ d → ℤ) (P : Fin r → Finset ℕ) (ell : Fin r → ℕ) (T : ℕ)
    (X ζ B η κ : ℝ) (hX : 1 < X) (hζ : 0 < ζ) (hκ : 0 < κ)
    (prime : ∀ i p, p ∈ P i → p.Prime) (large : ∀ i p, p ∈ P i → X^ζ ≤ (p : ℝ))
    (height : ∀ u A, (∀ i, A i ⊆ P i) → ∀ s ∈ patchBlockPath D start A u,
      minor u s ≠ 0 ∧ |(minor u s : ℝ)| ≤ X^B)
    (hT : 0 < T) (size : ∀ i, ell i+T < (P i).card)
    (avg : ∀ i, (((d+1)^r : ℕ) : ℝ)/T + (⌊(B*(r+1 : ℕ))/ζ⌋₊ : ℝ)/((P i).card-(ell i+T)) ≤ η) :
    ∃ A : Fin r → Finset ℕ, (∀ i, A i ⊆ P i ∧ ell i < (A i).card ∧ (A i).card ≤ ell i+T) ∧
      ∃ good : Finset D.box, (1-r*η/κ)*(D.box.card : ℝ) ≤ good.card ∧
        ∀ u ∈ good, ∀ i,
          (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath D start A u).map (minor u)).prod)).card : ℝ)
            ≤ κ*(A i).card := by
  have mono (u : D.box) (j : ℕ) (s : GridPatchState K σ d) (A : Fin r → Finset ℕ)
      (i : Fin r) (S T : Finset ℕ) (sub : S ⊆ T) :
      patchBlockKernel D u j s (Function.update A i S) ≤ patchBlockKernel D u j s (Function.update A i T) := by
    apply patchClassKernel_mono
    apply cumulativeBlockPrimes_mono
    intro l
    by_cases eqn : l = i
    · subst l; simpa using sub
    · simp only [Function.update_of_ne eqn]; exact Subset.rfl
  obtain ⟨A,blocks,many⟩ := regular_adaptive_blocks P ell T r (patchBlockKernel D)
    (fun u => patchResidueNext D u.val) start minor mono X ζ B η κ hX hζ hκ prime large height hT size
    (by simpa using avg)
  refine ⟨A,blocks,_,by simpa only [Fintype.card_coe] using many,?_⟩
  intro u hu i
  exact filter_card_le_of_fraction _ _ _ ((mem_filter.mp hu).2 i)

/-- The width, pool size and range factor are fixed before X or the moving
patches. Only a uniform height exponent for the nonzero path obstructions is
required from the geometric cover. At least half the original points survive
simultaneously in every block. -/
theorem patchRegularPrimeBlocks (r d : ℕ) (hr : 0 < r) (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i)
    (B γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 1 ≤ C ∧ ∀ X : ℝ, 1 < X → ∀ (D : GridPatchPlan K ι σ d)
      (start : D.box → GridPatchState K σ d) (minor : D.box → GridPatchState K σ d → ℤ),
      (∀ (u : D.box) (A : Fin r → Finset ℕ), ∀ s ∈ patchBlockPath D start A u,
        minor u s ≠ 0 ∧ |(minor u s : ℝ)| ≤ X^B) →
      ∃ A : Fin r → Finset ℕ, (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
        ∃ good : Finset D.box, (D.box.card : ℝ)/2 ≤ good.card ∧
          ∀ u ∈ good, ∀ i, (((A i).filter
            (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath D start A u).map (minor u)).prod)).card : ℝ) ≤ κ*(A i).card := by
  let η := κ / (2*r)
  have rpos : 0 < (r : ℝ) := by exact_mod_cast hr
  have hη : 0 < η := div_pos hκ (by positivity)
  let V := ((d+1)^r : ℕ)
  obtain ⟨T,hT⟩ := exists_nat_gt (2*(V : ℝ)/η)
  have Tpos : 0 < (T : ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) hη.le) hT
  have first : (V : ℝ)/T ≤ η/2 := (div_le_iff₀ Tpos).mpr (by nlinarith [(div_lt_iff₀ hη).mp hT])
  let ζ := γ/(T+1 : ℝ)
  have hζ : 0 < ζ := div_pos hγ (by positivity)
  have width : ζ*T ≤ γ := by
    have eqn : ζ*((T : ℝ)+1) = γ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let ell (i : Fin r) := ⌊(a i+γ)/ζ⌋₊
  let bad := ⌊(B*(r+1 : ℕ))/ζ⌋₊
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(bad : ℝ)/η)
  let t := (∑ i, ell i)+T+N+1
  have size (i : Fin r) : ell i+T < t := by
    have hi := single_le_sum (f := ell) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [t]; omega
  have second (i : Fin r) : (bad : ℝ)/((t : ℝ)-(ell i+T)) ≤ η/2 := by
    have hi := single_le_sum (f := ell) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have le : N ≤ t-(ell i+T) := by dsimp [t]; omega
    have pos : (ell i : ℝ)+T < t := by exact_mod_cast size i
    have hn : (N : ℝ) ≤ (t : ℝ)-(ell i+T) := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show N+(ell i+T) ≤ t by omega)
    exact (div_le_iff₀ (sub_pos.mpr pos)).mpr (by
      nlinarith [(div_lt_iff₀ hη).mp hN, mul_le_mul_of_nonneg_left hn hη.le])
  refine ⟨ζ,2^(r*t+1),hζ,one_le_pow₀ (by norm_num),?_⟩
  intro X hX D start minor height
  obtain ⟨P,card,disj,primes⟩ := disjoint_prime_pools r t (X^ζ) (Real.one_le_rpow hX.le hζ.le)
  obtain ⟨A,blocks,good,many,reg⟩ := regular_in_pools D start minor P ell T X ζ B η κ hX hζ hκ
    (fun i p hp => (primes i p hp).1) (fun i p hp => (primes i p hp).2.1)
    (fun u A _ => height u A) (by exact_mod_cast Tpos) (fun i => (card i) ▸ size i)
    (fun i => by rw [card]; exact (add_le_add first (second i)).trans_eq (by ring))
  refine ⟨A,fun i => physical_block_width _ _ _ _ _ (ha i) hγ hζ width (blocks i).2.1 (blocks i).2.2,
    fun i j ne => (disj i j ne).mono (blocks i).1 (blocks j).1,
    fun i p hp => primes i p ((blocks i).1 hp),good,?_,reg⟩
  have factor : 1-r*η/κ = 1/2 := by dsimp [η]; field_simp; ring
  rw [factor] at many
  linarith

/-- Every state along a retained point's path has enough distinct good
primes through stage i. This also applies to any factor of its obstruction. -/
theorem patchStageGoodProduct (D : GridPatchPlan K ι σ d) (start : D.box → GridPatchState K σ d)
    (minor : D.box → GridPatchState K σ d → ℤ) (A : Fin r → Finset ℕ) (u : D.box)
    (X ζ γ κ : ℝ) (hX : 1 ≤ X) (hζ : 0 ≤ ζ) (hγ : 0 < γ) (hκ : 0 ≤ κ) (κle : κ ≤ 1)
    (a ρ : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) (loss : κ*((∑ j, a j)+r*γ) ≤ γ/2)
    (width : ∀ j, a j+γ ≤ ζ*(A j).card) (disj : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (large : ∀ j p, p ∈ A j → X^ζ ≤ (p : ℝ))
    (target : ∀ i, ρ i ≤ ∑ j ∈ univ.filter (fun j : Fin r => j.val ≤ i.val), a j)
    (reg : ∀ j, (((A j).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath D start A u).map (minor u)).prod)).card : ℝ)
      ≤ κ*(A j).card) (i : Fin r) (s : GridPatchState K σ d) (mem : s ∈ patchBlockPath D start A u)
    (v : ℤ) (factor : v ∣ minor u s) :
    X^(ρ i+γ/2) ≤ ∏ p ∈ (cumulativeBlockPrimes A i.val).filter (fun p : ℕ => ¬ (p : ℤ) ∣ v), (p : ℝ) := by
  have dvd := factor.trans (List.dvd_prod (List.mem_map_of_mem mem))
  have bad (j : Fin r) : (((A j).filter (fun (p : ℕ) => (p : ℤ) ∣ v)).card : ℝ) ≤ κ*(A j).card := by
    apply le_trans _ (reg j)
    apply Nat.cast_le.mpr (card_le_card _)
    exact monotone_filter_right _ (fun _ _ h => h.trans dvd)
  exact (Real.rpow_le_rpow_of_exponent_le hX
    (physical_cumulative_margin a ρ _ γ ζ κ ha hγ hκ κle loss width target i)).trans
      (cumulative_good_prime_product A disj i.val v X ζ κ hX hζ large bad)

end
end SquareFreeQuintic
