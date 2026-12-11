/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.DeterminantMethod
import all SquareFreeQuintic.Determinant.Columns.MovingHilbert

/-! The strict finite-degree comparison at the single-block threshold. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter
open scoped Topology
noncomputable section

/-- A uniform number of columns in degree D for a base of degree e
and dimension k, embedded in n affine coordinates. -/
def projectedBlockLength (n k e D : ℕ) : ℕ := e*(D-n*e+k).choose k

/-- The single-block threshold, with height exponent u. -/
def projectedBlockThreshold (k e : ℕ) (u : ℝ) : ℝ :=
  (1+1/(k:ℝ))*u/(e:ℝ)^(1/(k:ℝ))

private theorem projectedBlockWeightLower (n k e : ℕ) (hk : 0 < k) (he : 0 < e)
    (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, n*e ≤ D ∧ 0 < D ∧ 0 < projectedBlockLength n k e D ∧
      let L := (projectedBlockLength n k e D:ℝ)
      L*D*((k:ℝ)/(k+1)*(e:ℝ)^(1/(k:ℝ))-ε) ≤ monomialWeight k (projectedBlockLength n k e D) := by
  let q := 1/(k:ℝ)
  let f := (k.factorial:ℝ)
  let w := (k:ℝ)/(k+1)
  let ℓ := projectedBlockLength n k e
  let g (D : ℕ) := (f*(ℓ D:ℝ))^q/(D:ℝ)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have fp : 0 < f := Nat.cast_pos.mpr k.factorial_pos
  have qp : 0 < q := one_div_pos.mpr kp
  have volume : Tendsto (fun D : ℕ => f*(ℓ D:ℝ)/(D:ℝ)^k) atTop (𝓝 (e:ℝ)) := by
    simpa only [ℓ,projectedBlockLength,Nat.cast_mul,f,mul_one,mul_div_assoc,mul_left_comm] using
      (normalizedChoose k (n*e)).const_mul (e:ℝ)
  have root : Tendsto g atTop (𝓝 ((e:ℝ)^q)) := by
    apply ((Real.continuousAt_rpow_const _ _ (Or.inr qp.le)).tendsto.comp volume).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with D hD
    have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
    change (f*(ℓ D:ℝ)/(D:ℝ)^k)^q = g D
    rw [Real.div_rpow (mul_nonneg fp.le (Nat.cast_nonneg _)) (pow_nonneg dp.le _),
      ← Real.rpow_natCast_mul dp.le]
    simp [g,q,kp.ne']
  obtain ⟨C,error⟩ := monomialWeightEstimate k hk
  have inv : Tendsto (fun D : ℕ => (D:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lower := (root.const_mul w).sub (inv.const_mul C)
  have near : w*(e:ℝ)^q-ε < w*(e:ℝ)^q-C*0 := by linarith
  filter_upwards [lower.eventually (lt_mem_nhds near),eventually_ge_atTop (n*e),eventually_gt_atTop (0:ℕ)] with D hrange large dp
  let L := (ℓ D:ℝ)
  have lp : 0 < ℓ D := Nat.mul_pos he (Nat.choose_pos (Nat.le_add_left ..))
  have lp' : 0 < L := Nat.cast_pos.mpr lp
  have dp' : 0 < (D:ℝ) := Nat.cast_pos.mpr dp
  have margin : (L*D)*(w*(e:ℝ)^q-ε) ≤ (L*D)*(w*g D-C*(D:ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left hrange.le (mul_nonneg lp'.le dp'.le)
  have term : (L*D)*(w*g D-C*(D:ℝ)⁻¹) = w*f^q*L^(1+q)-C*L := by
    dsimp only [g]
    rw [show (ℓ D:ℝ) = L from rfl,Real.mul_rpow fp.le lp'.le,add_comm 1 q,Real.rpow_add_one lp'.ne']
    field_simp [dp'.ne']
  refine ⟨large,dp,lp,?_⟩
  change (L*D)*(w*(e:ℝ)^q-ε) ≤ _
  rw [term] at margin
  exact margin.trans (by have h := (abs_le.mp (error (ℓ D))).1; linarith only [h])

/-- A fixed margin above the threshold gives a strict comparison at all
sufficiently large section degrees. Both height and prime exponents
may vary. The degree and slack precede the choice of any base or box. -/
theorem projectedBlockFiniteBudget (n k e : ℕ) (hk : 0 < k) (he : 0 < e)
    (R γ : ℝ) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ D : ℕ in atTop, n*e ≤ D ∧ 0 < D ∧ 0 < projectedBlockLength n k e D ∧
      ∀ u ρ : ℝ, 0 ≤ ρ → ρ ≤ R → projectedBlockThreshold k e u+γ ≤ ρ →
        (projectedBlockLength n k e D:ℝ)*D*u+δ ≤ ρ*monomialWeight k (projectedBlockLength n k e D) := by
  let q := 1/(k:ℝ)
  let v := (k:ℝ)/(k+1)*(e:ℝ)^q
  let δ := γ*v/2
  let ε := δ/(max R 1)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ep : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  have vp : 0 < v := by
    exact mul_pos (div_pos kp (by positivity)) (Real.rpow_pos_of_pos ep q)
  have δp : 0 < δ := half_pos (mul_pos hγ vp)
  have rc : 0 < max R 1 := zero_lt_one.trans_le (le_max_right ..)
  have εp : 0 < ε := div_pos δp rc
  refine ⟨δ,δp,?_⟩
  filter_upwards [projectedBlockWeightLower n k e hk he ε εp] with D h
  obtain ⟨large,dp,lp,lower⟩ := h
  refine ⟨large,dp,lp,?_⟩
  intro u ρ hp top margin
  let L := (projectedBlockLength n k e D:ℝ)
  have mult : (1:ℝ) ≤ L*D := by
    dsimp only [L]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos lp dp))
  have threshold : projectedBlockThreshold k e u*v = u := by
    dsimp only [projectedBlockThreshold,v,q]
    field_simp [kp.ne',(Real.rpow_pos_of_pos ep q).ne']
  have height : u+γ*v ≤ ρ*v := by
    have h := mul_le_mul_of_nonneg_right margin vp.le
    rwa [add_mul,threshold] at h
  have loss : ρ*ε ≤ δ := calc
    _ ≤ max R 1*ε := mul_le_mul_of_nonneg_right (top.trans (le_max_left ..)) εp.le
    _ = δ := mul_div_cancel₀ _ rc.ne'
  have slack : u+δ ≤ ρ*(v-ε) := by dsimp only [δ] at loss ⊢; nlinarith only [height,loss]
  change L*D*u+δ ≤ _
  calc
    _ ≤ (L*D)*(u+δ) := by nlinarith only [mul_le_mul_of_nonneg_right mult δp.le]
    _ ≤ (L*D)*(ρ*(v-ε)) := mul_le_mul_of_nonneg_left slack (zero_le_one.trans mult)
    _ = ρ*((L*D)*(v-ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower hp

end
end SquareFreeQuintic
