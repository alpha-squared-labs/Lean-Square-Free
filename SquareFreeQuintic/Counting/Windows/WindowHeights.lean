/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.IntegralGrid

@[expose] public section
namespace SquareFreeQuintic
open Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The two original-coordinate exponents on a whole dyadic window.
The factor two at the upper end of the divisor interval is kept in the constant. -/
theorem dyadicBalancedHeights {X P d C lo hi x y : ℝ} (hx : 0 < X) (hc : 0 < C)
    (lower : X^lo ≤ P) (upper : P ≤ X^hi) (dp : P ≤ d) (pd : d ≤ 2*P)
    (ha : comparable C x (d^(1/5:ℝ))) (hb : comparable C y (X*d^(-2/5:ℝ))) :
    0 < x ∧ 0 < y ∧ x ≤ (C*(2:ℝ)^(1/5:ℝ))*X^(hi/5) ∧ y ≤ C*X^((5-2*lo)/5) := by
  have hd := (Real.rpow_pos_of_pos hx lo).trans_le (lower.trans dp)
  have aa := Real.rpow_le_rpow hd.le (pd.trans (mul_le_mul_of_nonneg_left upper (by norm_num)))
    (by norm_num : 0 ≤ (1/5:ℝ))
  have bb := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx lo) (lower.trans dp) (by norm_num : (-2/5:ℝ) ≤ 0)
  refine ⟨(div_pos (Real.rpow_pos_of_pos hd _) hc).trans_le ha.1,
    (div_pos (mul_pos hx (Real.rpow_pos_of_pos hd _)) hc).trans_le hb.1,?_,?_⟩
  · rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le] at aa
    convert ha.2.trans (mul_le_mul_of_nonneg_left aa hc.le) using 1
    ring_nf
  · have merge : X*(X^lo)^(-2/5:ℝ) = X^((5-2*lo)/5) := by
      rw [← Real.rpow_mul hx.le,show (5-2*lo)/5 = 1+lo*(-2/5) by ring,Real.rpow_add hx,Real.rpow_one]
    exact hb.2.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left bb hx.le).trans_eq merge) hc.le)

/-- On a quintic dyadic window. The same representatives satisfy the balanced
grid incidence and both original-coordinate height estimates at every
embedding. All three constants are fixed before the scale and window. -/
theorem quinticWindowFactorization {K : Type} [Field K] [NumberField K] (f : IntPoly)
    (hf : IrreducibleQuintic f) (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (model : RootModel f θ)
    (a : ℝ) (ha : 1 ≤ a) :
    ∃ reps : Finset (Ideal (𝓞 K)), ∃ μ : ℕ, 0 < μ ∧ ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ᶠ X : ℝ in atTop, ∀ lo hi P : ℝ, X^lo ≤ P → P ≤ X^hi → ∀ n d : ℕ,
        a*X < n → (n:ℝ) ≤ 2*a*X → P ≤ d → (d:ℝ) < 2*P → d.Coprime f.discr.natAbs →
        (d:ℤ)^2 ∣ f.eval (n:ℤ) → ∃ I ∈ reps, I ≠ ⊥ ∧ ∃ α β : 𝓞 K,
          (Algebra.norm ℤ α).natAbs = d*Ideal.absNorm I ∧ balancedIntegralInput T θ μ C (n,α,β) ∧
          ∀ σ : K →ₐ[ℚ] ℂ, 0 < ‖σ (α:K)‖ ∧ 0 < ‖σ (β:K)‖ ∧
            ‖σ (α:K)‖ ≤ H*X^(hi/5) ∧ ‖σ (β:K)‖ ≤ C*X^((5-2*lo)/5) := by
  obtain ⟨reps,μ,hμ,C,hC,all⟩ := balancedFactorization f hf θ model a ha
  refine ⟨reps,μ,hμ,C,C*(2:ℝ)^(1/5:ℝ),hC,by positivity,?_⟩
  filter_upwards [all,eventually_gt_atTop (0:ℝ)] with X factor hx lo hi P lower upper n d h₁ h₂ dp pd cop dvd
  have hd := (Real.rpow_pos_of_pos hx lo).trans_le (lower.trans dp)
  obtain ⟨I,mem,ne,α,β,eqn,norm,emb⟩ := factor n d h₁ h₂ (by exact_mod_cast hd) cop dvd
  have pair (σ : K →ₐ[ℚ] ℂ) := emb σ
  simp only [Nat.cast_ofNat] at pair
  refine ⟨I,mem,ne,α,β,norm,⟨eqn,_,_,Real.rpow_pos_of_pos hd _,mul_pos hx (Real.rpow_pos_of_pos hd _),
    fun i => pair (RingHom.equivRatAlgHom K ℂ (T.σ i))⟩,fun σ => ?_⟩
  exact dyadicBalancedHeights hx hC lower upper dp pd.le (pair σ).1 (pair σ).2

/-- The original-coordinate height, including the fixed
equal bidegree of the field-extension multipliers. -/
theorem windowBidegreeHeight (a b n : ℕ) (ha : 0 < a) (hi co : ℝ) :
    ((a+n : ℕ):ℝ)*(hi/5)+((b+n : ℕ):ℝ)*(co/5) =
      (a:ℝ)*((hi+((b:ℝ)/a)*co)/5)+(n:ℝ)*((hi+co)/5) := by
  push_cast
  field_simp [(Nat.cast_pos.mpr ha : 0 < (a:ℝ)).ne']
  ring

end
end SquareFreeQuintic
