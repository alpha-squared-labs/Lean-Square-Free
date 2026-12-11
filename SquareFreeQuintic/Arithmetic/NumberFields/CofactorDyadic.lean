/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic

/-! A fixed cofactor on one dyadic input interval. -/

@[expose] public section

namespace SquareFreeQuintic
open scoped NumberField

noncomputable section

private def cofactorSign (s : Bool) : ℂ := if s then 1 else -1

private theorem cofactorCrossProduct {R : Type*} [CommRing R] {a b μ n m x y u v : R}
    (hx : x ^ 2 = μ * (n - a)) (hy : y ^ 2 = μ * (n - b))
    (hu : u ^ 2 = μ * (m - a)) (hv : v ^ 2 = μ * (m - b)) :
    (x * v - u * y) * (x * v + u * y) = μ ^ 2 * (n - m) * (a - b) := by
  calc
    _ = x ^ 2 * v ^ 2 - u ^ 2 * y ^ 2 := by ring
    _ = _ := by rw [hx, hy, hu, hv]; ring

private theorem cofactorSquarePair {C T μ n : ℝ} {a b x y : ℂ}
    (hC : 0 < C) (hT : 16 * C ≤ T) (hμ : 0 < μ) (hn : T ≤ n)
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hx : x ^ 2 = (μ : ℂ) * ((n : ℂ) - a)) (hy : y ^ 2 = (μ : ℂ) * ((n : ℂ) - b)) :
    μ * T / 2 ≤ ‖y‖ ^ 2 ∧ ∃ s : Bool, ‖x / y - cofactorSign s‖ ≤ 1 / 2 := by
  have hpos : 0 < T := by linarith
  have hnpos : 0 < n := hpos.trans_le hn
  have hden : T / 2 ≤ ‖(n : ℂ) - b‖ := by
    have h := norm_sub_norm_le (n : ℂ) b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos] at h
    linarith
  have hyNorm : ‖y‖ ^ 2 = μ * ‖(n : ℂ) - b‖ := by
    rw [← norm_pow, hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hyLower : μ * T / 2 ≤ ‖y‖ ^ 2 := by
    rw [hyNorm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hden hμ.le
  have hden0 : (n : ℂ) - b ≠ 0 := by
    intro h
    simp [h, not_le.mpr (show 0 < T / 2 by positivity)] at hden
  have hr : (x / y) ^ 2 - 1 = (b - a) / ((n : ℂ) - b) := by
    rw [div_pow, hx, hy, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hμ.ne')]
    field_simp
    ring
  have hnorm : ‖(x / y) ^ 2 - 1‖ ≤ 1 / 4 := by
    rw [hr, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden0)]
    linarith [norm_sub_le b a]
  refine ⟨hyLower, ?_⟩
  by_cases hs : ‖x / y - 1‖ ≤ 1 / 2
  · exact ⟨true, hs⟩
  refine ⟨false, ?_⟩
  change ‖x / y - (-1)‖ ≤ 1 / 2
  rw [sub_neg_eq_add]
  by_contra! hs'
  have hprod := mul_lt_mul (not_le.mp hs) hs'.le (by norm_num : (0 : ℝ) < 1 / 2) (norm_nonneg _)
  rw [← norm_mul, show (x / y - 1) * (x / y + 1) = (x / y) ^ 2 - 1 by ring] at hprod
  linarith

private theorem cofactorCrossNorm_lt_one {C T μ n m : ℝ} {a b x y u v : ℂ} {s : Bool}
    (hT : 0 < T) (hμ : 0 < μ) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hx : x ^ 2 = (μ : ℂ) * ((n : ℂ) - a)) (hy : y ^ 2 = (μ : ℂ) * ((n : ℂ) - b))
    (hu : u ^ 2 = (μ : ℂ) * ((m : ℂ) - a)) (hv : v ^ 2 = (μ : ℂ) * ((m : ℂ) - b))
    (hyLower : μ * T / 2 ≤ ‖y‖ ^ 2) (hvLower : μ * T / 2 ≤ ‖v‖ ^ 2)
    (hs : ‖x / y - cofactorSign s‖ ≤ 1 / 2) (hs' : ‖u / v - cofactorSign s‖ ≤ 1 / 2)
    (hgap : 4 * μ * C * |n - m| < T) : ‖x * v - u * y‖ < 1 := by
  have hLower : 0 < μ * T / 2 := by positivity
  have hy0 : y ≠ 0 := by
    intro h
    simp [h, not_le.mpr hLower] at hyLower
  have hv0 : v ≠ 0 := by
    intro h
    simp [h, not_le.mpr hLower] at hvLower
  have herr : ‖(x / y + u / v) - (cofactorSign s + cofactorSign s)‖ ≤ 1 := by
    rw [show (x / y + u / v) - (cofactorSign s + cofactorSign s) =
      (x / y - cofactorSign s) + (u / v - cofactorSign s) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hsign : ‖cofactorSign s + cofactorSign s‖ = 2 := by
    cases s <;> norm_num [cofactorSign, ← two_mul, norm_mul]
  have hone : 1 ≤ ‖x / y + u / v‖ := by
    have h := norm_sub_norm_le (cofactorSign s + cofactorSign s) (x / y + u / v)
    rw [hsign, norm_sub_rev] at h
    linarith
  have hbase : μ * T / 2 ≤ ‖y * v‖ := by
    apply (sq_le_sq₀ hLower.le (norm_nonneg _)).mp
    rw [norm_mul, mul_pow, sq]
    exact mul_le_mul hyLower hvLower hLower.le (sq_nonneg _)
  have hplus : μ * T / 2 ≤ ‖x * v + u * y‖ := by
    rw [show x * v + u * y = (y * v) * (x / y + u / v) by field_simp, norm_mul]
    exact hbase.trans (le_mul_of_one_le_right (norm_nonneg _) hone)
  have hab : ‖a - b‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
  have hproduct : ‖(x * v - u * y) * (x * v + u * y)‖ < μ * T / 2 := by
    rw [cofactorCrossProduct hx hy hu hv, norm_mul, norm_mul, norm_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ]
    calc
      _ ≤ μ ^ 2 * |n - m| * (2 * C) := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = (μ / 2) * (4 * μ * C * |n - m|) := by ring
      _ < μ * T / 2 := by rw [mul_div_right_comm]; exact mul_lt_mul_of_pos_left hgap (by positivity)
  rw [norm_mul] at hproduct
  by_contra! h
  exact hproduct.not_ge (hplus.trans (le_mul_of_one_le_left (norm_nonneg _) h))

/-- For fixed `μ` and two distinct conjugates of `θ`, a single bound works for
all cofactors and all intervals `T < n ≤ 2T`. The square of the difference of
the cross products of two square-root pairs is integral in the fixed field `L`. -/
theorem fixedCofactorDyadicOfEmbeddings {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (φ ψ : K →+* L) (θ : 𝓞 K) (hθ : φ θ ≠ ψ θ)
    (μ : ℕ) (hμ : 0 < μ) :
    ∃ B : ℕ, ∀ (β : 𝓞 K) (T : ℝ), β ≠ 0 →
      let S := {n : ℕ | T < (n : ℝ) ∧ (n : ℝ) ≤ 2 * T ∧
        ∃ α : 𝓞 K, α ^ 2 * β = (μ : 𝓞 K) * ((n : 𝓞 K) - θ)}
      S.Finite ∧ S.ncard ≤ B := by
  classical
  let C : ℝ := 1 + NumberField.house (φ θ) + NumberField.house (ψ θ)
  have hCa := NumberField.house_nonneg (φ θ)
  have hCb := NumberField.house_nonneg (ψ θ)
  have hC : 0 < C := by dsimp [C]; linarith
  let M := ⌊4 * (μ : ℝ) * C⌋₊ + 1
  have hM : 4 * (μ : ℝ) * C < M := by simpa [M] using Nat.lt_floor_add_one (4 * (μ : ℝ) * C)
  let B : ℕ := (Finset.Iic ⌊32 * C⌋₊).card + (2 * M + 1) * 2 ^ Fintype.card (L →+* ℂ)
  refine ⟨B, ?_⟩
  intro β T _ S
  have hfinite : S.Finite := (Finset.Iic ⌊2 * T⌋₊).finite_toSet.subset fun n hn =>
    Finset.mem_Iic.mpr (Nat.le_floor hn.2.1)
  refine ⟨hfinite, ?_⟩
  by_cases hT : 16 * C ≤ T
  swap
  · have hsub : S ⊆ (Finset.Iic ⌊32 * C⌋₊ : Finset ℕ) := fun n hn =>
      Finset.mem_Iic.mpr (Nat.le_floor (hn.2.1.trans (by linarith)))
    exact ((Set.ncard_le_ncard hsub).trans_eq (Set.ncard_coe_finset _)).trans (Nat.le_add_right ..)
  have hTpos : 0 < T := by linarith
  have hμpos : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  let φ' := NumberField.RingOfIntegers.mapRingHom φ
  let ψ' := NumberField.RingOfIntegers.mapRingHom ψ
  let ev (σ : L →+* ℂ) : 𝓞 L →+* ℂ := σ.comp (algebraMap (𝓞 L) L)
  have ha (σ : L →+* ℂ) : ‖ev σ (φ' θ)‖ ≤ C :=
    (NumberField.norm_embedding_le_house (φ θ) σ).trans (by dsimp [C]; linarith)
  have hb (σ : L →+* ℂ) : ‖ev σ (ψ' θ)‖ ≤ C :=
    (NumberField.norm_embedding_le_house (ψ θ) σ).trans (by dsimp [C]; linarith)
  choose α hα using fun n : S => n.property.2.2
  choose q hq using fun σ : L →+* ℂ => IsAlgClosed.exists_pow_nat_eq (ev σ (φ' β)) zero_lt_two
  choose r hr using fun σ : L →+* ℂ => IsAlgClosed.exists_pow_nat_eq (ev σ (ψ' β)) zero_lt_two
  let x (σ : L →+* ℂ) (n : S) := q σ * ev σ (φ' (α n))
  let y (σ : L →+* ℂ) (n : S) := r σ * ev σ (ψ' (α n))
  have hx (σ : L →+* ℂ) (n : S) : (x σ n) ^ 2 = ((μ : ℝ) : ℂ) *
      (((n.val : ℝ) : ℂ) - ev σ (φ' θ)) := by
    have h := congrArg (fun z : 𝓞 K => ev σ (φ' z)) (hα n)
    simpa only [x, mul_pow, hq, map_pow, map_mul, map_sub, map_natCast,
      mul_comm (ev σ (φ' β)), Complex.ofReal_natCast] using h
  have hy (σ : L →+* ℂ) (n : S) : (y σ n) ^ 2 = ((μ : ℝ) : ℂ) *
      (((n.val : ℝ) : ℂ) - ev σ (ψ' θ)) := by
    have h := congrArg (fun z : 𝓞 K => ev σ (ψ' z)) (hα n)
    simpa only [y, mul_pow, hr, map_pow, map_mul, map_sub, map_natCast,
      mul_comm (ev σ (ψ' β)), Complex.ofReal_natCast] using h
  have hlocal (σ : L →+* ℂ) (n : S) :=
    cofactorSquarePair hC hT hμpos n.property.1.le (ha σ) (hb σ) (hx σ n) (hy σ n)
  choose s hs using fun (n : S) (σ : L →+* ℂ) => (hlocal σ n).2
  let t (n : S) : ℝ := (M : ℝ) * (n.val / T)
  have ht0 (n : S) : 0 ≤ t n := by dsimp [t]; positivity
  have ht (n : S) : t n ≤ ↑(2 * M : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hTpos).mpr n.property.2.1) (Nat.cast_nonneg _)
  let key (n : S) : Fin (2 * M + 1) × ((L →+* ℂ) → Bool) :=
    (⟨⌊t n⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (ht n))⟩, s n)
  have hinj : Function.Injective key := by
    intro n m hnm
    by_contra hne
    have hnval : n.val ≠ m.val := fun h => hne (Subtype.ext h)
    have hfloor : ⌊t n⌋₊ = ⌊t m⌋₊ := congrArg (fun k => k.1.val) hnm
    have hf₁ := (Nat.floor_eq_iff (ht0 n)).mp rfl
    have hf₂ := (Nat.floor_eq_iff (ht0 m)).mp hfloor.symm
    have hbin : |t n - t m| < 1 := abs_lt.mpr (by constructor <;> linarith)
    have hgap : 4 * (μ : ℝ) * C * |(n.val : ℝ) - m.val| < T := by
      have heq : t n - t m = (M : ℝ) * (((n.val : ℝ) - m.val) / T) := by dsimp [t]; ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hTpos,
        ← mul_div_assoc, div_lt_iff₀ hTpos, one_mul] at hbin
      exact (mul_le_mul_of_nonneg_right hM.le (abs_nonneg _)).trans_lt hbin
    let D := φ' (α n) * ψ' (α m) - φ' (α m) * ψ' (α n)
    let Q := φ' β * ψ' β * D ^ 2
    have hQ (σ : L →+* ℂ) : ev σ Q = (x σ n * y σ m - x σ m * y σ n) ^ 2 := by
      simp only [Q, D, x, y, map_mul, map_pow, map_sub, ← hq, ← hr]
      ring
    have hQ0 : Q ≠ 0 := by
      intro hzero
      let σ : L →+* ℂ := Classical.arbitrary _
      have hcross := cofactorCrossProduct (hx σ n) (hy σ n) (hx σ m) (hy σ m)
      have hdiff : ev σ (φ' θ) ≠ ev σ (ψ' θ) := σ.injective.ne hθ
      have hinput : ((n.val : ℝ) : ℂ) ≠ ((m.val : ℝ) : ℂ) := by exact_mod_cast hnval
      have hp : (((μ : ℝ) : ℂ) ^ 2) * (((n.val : ℝ) : ℂ) - ((m.val : ℝ) : ℂ)) *
          (ev σ (φ' θ) - ev σ (ψ' θ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hμpos.ne'))
          (sub_ne_zero.mpr hinput)) (sub_ne_zero.mpr hdiff)
      have hd : (x σ n * y σ m - x σ m * y σ n) ^ 2 = 0 := by
        rw [← hQ, hzero, map_zero]
      rw [sq_eq_zero_iff.mp hd, zero_mul] at hcross
      exact hp hcross.symm
    obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hQ0
    have hsign : s n σ = s m σ := congrFun (congrArg Prod.snd hnm) σ
    have hsmall := cofactorCrossNorm_lt_one hTpos hμpos (ha σ) (hb σ)
      (hx σ n) (hy σ n) (hx σ m) (hy σ m) (hlocal σ n).1 (hlocal σ m).1 (hs n σ)
      (hsign ▸ hs m σ) hgap
    have hh : 1 ≤ ‖ev σ Q‖ := hσ
    rw [hQ, norm_pow] at hh
    exact (pow_lt_one₀ (norm_nonneg _) hsmall two_ne_zero).not_ge hh
  let := hfinite.fintype
  rw [← Set.fintypeCard_eq_ncard]
  calc
    _ ≤ Fintype.card (Fin (2 * M + 1) × ((L →+* ℂ) → Bool)) := Fintype.card_le_of_injective key hinj
    _ = (2 * M + 1) * 2 ^ Fintype.card (L →+* ℂ) := by simp
    _ ≤ B := Nat.le_add_left ..

end
end SquareFreeQuintic
