/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Trees.Projected.GridProjectedTreePrimes
import all SquareFreeQuintic.Counting.Trees.PatchPrimeBlocks

/-! Common prime pools for varying window thresholds. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset OAI.QuarticPowerFree
noncomputable section
open scoped Classical

variable {K ι σ : Type*} [Field K] {d r : ℕ}

/-- The prime scale, pool range and block-size cap can all be chosen before
the target widths vary in a fixed compact interval. The disjoint pools have
fixed finite cardinality, supplied by `OAI.QuarticPowerFree.disjoint_prime_pools`
through repeated applications of Bertrand's postulate. -/
theorem patchRegularPrimeBlocksUniform (r d : ℕ) (hr : 0 < r)
    (amax B γ κ : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ (ζ C : ℝ) (cap : ℕ), 0 < ζ ∧ 1 ≤ C ∧
      ∀ (a : Fin r → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ amax) →
      ∀ X : ℝ, 1 < X → ∀ (D : GridPatchPlan K ι σ d)
        (start : D.box → GridPatchState K σ d) (minor : D.box → GridPatchState K σ d → ℤ),
        (∀ (u : D.box) (A : Fin r → Finset ℕ), ∀ s ∈ patchBlockPath D start A u,
          minor u s ≠ 0 ∧ |(minor u s : ℝ)| ≤ X^B) →
        ∃ A : Fin r → Finset ℕ, (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ ∧ (A i).card ≤ cap) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
          ∃ good : Finset D.box, (D.box.card : ℝ)/2 ≤ good.card ∧
            ∀ u ∈ good, ∀ i, (((A i).filter
              (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath D start A u).map (minor u)).prod)).card : ℝ)
                ≤ κ*(A i).card := by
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
  let ellCap := ⌊(amax+γ)/ζ⌋₊
  let bad := ⌊(B*(r+1 : ℕ))/ζ⌋₊
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(bad : ℝ)/η)
  let t := ellCap+T+N+1
  refine ⟨ζ,2^(r*t+1),ellCap+T,hζ,one_le_pow₀ (by norm_num),?_⟩
  intro a ha X hX D start minor height
  let ell (i : Fin r) := ⌊(a i+γ)/ζ⌋₊
  have caps (i : Fin r) : ell i ≤ ellCap := by
    have sum : a i+γ ≤ amax+γ := by linarith [(ha i).2]
    exact Nat.floor_mono (div_le_div_of_nonneg_right sum hζ.le)
  have size (i : Fin r) : ell i+T < t := by
    have := caps i
    dsimp [t]
    omega
  have second (i : Fin r) : (bad : ℝ)/((t : ℝ)-(ell i+T)) ≤ η/2 := by
    have pos : (ell i : ℝ)+T < t := by exact_mod_cast size i
    have hn : (N : ℝ) ≤ (t : ℝ)-(ell i+T) := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show N+(ell i+T) ≤ t by
        have := caps i
        dsimp [t]
        omega)
    exact (div_le_iff₀ (sub_pos.mpr pos)).mpr (by
      nlinarith [(div_lt_iff₀ hη).mp hN, mul_le_mul_of_nonneg_left hn hη.le])
  obtain ⟨P,card,disj,primes⟩ := disjoint_prime_pools r t (X^ζ) (Real.one_le_rpow hX.le hζ.le)
  obtain ⟨A,blocks,good,many,reg⟩ := regular_in_pools D start minor P ell T X ζ B η κ hX hζ hκ
    (fun i p hp => (primes i p hp).1) (fun i p hp => (primes i p hp).2.1)
    (fun u A _ => height u A) (by exact_mod_cast Tpos) (fun i => (card i) ▸ size i)
    (fun i => by rw [card]; exact (add_le_add first (second i)).trans_eq (by ring))
  refine ⟨A,?_,fun i j ne => (disj i j ne).mono (blocks i).1 (blocks j).1,
    fun i p hp => primes i p ((blocks i).1 hp),good,?_,reg⟩
  · intro i
    obtain ⟨lo,hi⟩ := physical_block_width _ _ _ _ _ (ha i).1 hγ hζ width (blocks i).2.1 (blocks i).2.2
    exact ⟨lo,hi,(blocks i).2.2.trans (Nat.add_le_add_right (caps i) T)⟩
  · have factor : 1-r*η/κ = 1/2 := by dsimp [η]; field_simp; ring
    rw [factor] at many
    linarith

/-- Finite endpoint obstructions of bounded height can be included in the
same uniform choice of primes and the same regular subset of the actual tree. -/
theorem gridProjectedRegularBlocksUniformOfExtra (D N : ℕ) (hr : 0 < r) (amax w γ κ : ℝ)
    (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ (ζ C X₀ : ℝ) (cap : ℕ), 0 < ζ ∧ 1 ≤ C ∧ 1 ≤ X₀ ∧
      ∀ (a : Fin r → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ amax) →
      ∀ X : ℝ, X₀ < X → ∀ (T : GridChartTree ι d)
        (L : GridChartProjectionCovers T) (start : T.box → GridPatchState ℂ GridProjectedNode d),
        (∀ u : T.box, gridProjectedStateAt T L 0 u (start u)) →
        (∀ i ≤ r, gridTreeDegree T i ≤ D) → T.H ≤ X^w →
        ∀ extra : T.box → GridPatchState ℂ GridProjectedNode d → ℤ,
        (∀ (u : T.box) (A : Fin r → Finset ℕ) (s : GridPatchState ℂ GridProjectedNode d),
          s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u →
          extra u s ≠ 0 ∧ |(extra u s:ℝ)| ≤ X^(N:ℝ)) →
        ∃ (minor : T.box → GridPatchState ℂ GridProjectedNode d → ℤ) (A : Fin r → Finset ℕ),
          (∀ u s, s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u →
            minor u s ≠ 0 ∧ extra u s ∣ minor u s ∧ gridChartGoodAway T u (gridProjectedAmbientState s) (minor u s) ∧
            gridChartProjectedGoodAway T L u (gridProjectedAmbientState s) (minor u s)) ∧
          (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ ∧ (A i).card ≤ cap) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
          ∃ good : Finset T.box, (T.box.card : ℝ)/2 ≤ good.card ∧ ∀ u ∈ good, ∀ i,
            (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath (gridProjectedTreePlan T L) start A u).map (minor u)).prod)).card : ℝ)
              ≤ κ*(A i).card := by
  obtain ⟨K,hK,B,bound⟩ := gridProjectedPathObstructions (ι := ι) (d := d) (r := r) D
  obtain ⟨ζ,C,cap,hζ,hC,select⟩ := patchRegularPrimeBlocksUniform (K := ℂ) (ι := ι) (σ := GridProjectedNode)
    r d hr amax (1+w*B+N) γ κ hγ hκ
  refine ⟨ζ,C,K,cap,hζ,hC,hK,?_⟩
  intro a ha X hX T L start root stages height extra extraBound
  have pos := zero_lt_one.trans_le (hK.trans hX.le)
  obtain ⟨basic,good⟩ := bound T L start root stages
  let minor (u : T.box) (s : GridPatchState ℂ GridProjectedNode d) := basic u s*extra u s
  have scale : K*T.H^B ≤ X^(1+w*(B : ℝ)) := calc
    _ ≤ X*(X^w)^B := mul_le_mul hX.le (pow_le_pow_left₀ (zero_le_one.trans T.one_le) height B)
      (pow_nonneg (zero_le_one.trans T.one_le) _) pos.le
    _ = _ := by rw [Real.rpow_add pos,Real.rpow_one,Real.rpow_mul pos.le,Real.rpow_natCast]
  have control (u : T.box) (A : Fin r → Finset ℕ) (s : GridPatchState ℂ GridProjectedNode d)
      (hs : s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u) :
      minor u s ≠ 0 ∧ |(minor u s:ℝ)| ≤ X^(1+w*(B:ℝ)+N) := by
    obtain ⟨extraLive,extraHeight⟩ := extraBound u A s hs
    refine ⟨mul_ne_zero (good u A s hs).1 extraLive,?_⟩
    rw [show (minor u s:ℝ)=(basic u s:ℝ)*(extra u s:ℝ) by exact Int.cast_mul ..,abs_mul,Real.rpow_add pos]
    exact mul_le_mul ((good u A s hs).2.1.trans scale) extraHeight (abs_nonneg _) (Real.rpow_nonneg pos.le _)
  obtain ⟨A,width,disj,primes,points,many,regular⟩ := select a ha X (hK.trans_lt hX)
    (gridProjectedTreePlan T L) start minor control
  refine ⟨minor,A,?_,width,disj,primes,points,many,regular⟩
  intro u s hs
  have avoid (p : ℕ) (hp : ¬(p:ℤ) ∣ minor u s) : ¬(p:ℤ) ∣ basic u s :=
    fun div => hp (dvd_mul_of_dvd_left div _)
  obtain ⟨C,eq,base⟩ := (good u A s hs).2.2.1
  obtain ⟨C',eq',proj⟩ := (good u A s hs).2.2.2
  refine ⟨(control u A s hs).1,⟨basic u s,mul_comm _ _⟩,⟨C,eq,fun p _ hp => base p (avoid p hp)⟩,C',eq',?_⟩
  intro side drop
  obtain ⟨Q,label,works⟩ := proj side drop
  exact ⟨Q,label,fun p _ hp => works p (avoid p hp)⟩

/-- Use the same constants for varying allowed windows and lattice layers.
The exceptional-prime test still uses the actual refined path. -/
theorem gridProjectedRegularBlocksUniform (D : ℕ) (hr : 0 < r) (amax w γ κ : ℝ)
    (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ (ζ C X₀ : ℝ) (cap : ℕ), 0 < ζ ∧ 1 ≤ C ∧ 1 ≤ X₀ ∧
      ∀ (a : Fin r → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ amax) →
      ∀ X : ℝ, X₀ < X → ∀ (T : GridChartTree ι d)
        (L : GridChartProjectionCovers T) (start : T.box → GridPatchState ℂ GridProjectedNode d),
        (∀ u : T.box, gridProjectedStateAt T L 0 u (start u)) →
        (∀ i ≤ r, gridTreeDegree T i ≤ D) → T.H ≤ X^w →
        ∃ (minor : T.box → GridPatchState ℂ GridProjectedNode d → ℤ) (A : Fin r → Finset ℕ),
          (∀ u s, s ∈ patchBlockPath (gridProjectedTreePlan T L) start A u →
            minor u s ≠ 0 ∧ gridChartGoodAway T u (gridProjectedAmbientState s) (minor u s) ∧
            gridChartProjectedGoodAway T L u (gridProjectedAmbientState s) (minor u s)) ∧
          (∀ i, a i+γ ≤ ζ*(A i).card ∧ ζ*(A i).card ≤ a i+2*γ ∧ (A i).card ≤ cap) ∧
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i p, p ∈ A i → p.Prime ∧ X^ζ ≤ (p : ℝ) ∧ (p : ℝ) ≤ C*X^ζ) ∧
          ∃ good : Finset T.box, (T.box.card : ℝ)/2 ≤ good.card ∧ ∀ u ∈ good, ∀ i,
            (((A i).filter (fun (p : ℕ) => (p : ℤ) ∣ ((patchBlockPath (gridProjectedTreePlan T L) start A u).map (minor u)).prod)).card : ℝ)
              ≤ κ*(A i).card := by
  obtain ⟨ζ,C,X₀,cap,hζ,hC,hX₀,chooseBlocks⟩ :=
    gridProjectedRegularBlocksUniformOfExtra (ι := ι) (d := d) D 0 hr amax w γ κ hγ hκ
  refine ⟨ζ,C,X₀,cap,hζ,hC,hX₀,?_⟩
  intro a ha X hX T L start root stages height
  obtain ⟨minor,A,good,width,disj,primes,points,many,regular⟩ :=
    chooseBlocks a ha X hX T L start root stages height (fun _ _ => 1) (by simp)
  exact ⟨minor,A,fun u s hs => ⟨(good u s hs).1,(good u s hs).2.2⟩,
    width,disj,primes,points,many,regular⟩

end
end SquareFreeQuintic
