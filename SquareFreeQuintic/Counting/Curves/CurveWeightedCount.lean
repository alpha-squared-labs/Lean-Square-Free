/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Curves.CurveWeightedRows
public import SquareFreeQuintic.Determinant.ShortLattice.CurveWeightedBudget

/-! The unequal-height estimate on the actual (1,b) single-pole rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- One auxiliary prime suffices for this weighted count on a single-pole
curve with a linear left coordinate. The right height supplies the exponent
`1/b`, uniformly in the branch, both mixed degrees, and `P`. -/
theorem curveSinglePoleWeightedCount {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (θ : 𝓞 L) (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) (E C ε : ℝ) (e : 0≤E) (c : 0≤C) (pos : 0<ε) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) {a b : ℕ} (F : CurveParameterForms a b),
      a+b≤M → a=1 → 0<b → ∀ S : Set (ℕ×ℕ), S.Finite →
      CurveRowsInWindow T D σ θ μ m F E C X P S →
      CurvePoleSlices T θ μ m ℓ C₀ F (curveParameterHeight E C X P) (fun k => (k:ℝ)≤X^(ε/2)) →
      (S.ncard:ℝ)≤B*(X*P^(-2/5:ℝ))^(1/(b:ℝ))*X^ε := by
  have pd : 0<ε/2 := by linarith
  obtain ⟨u,height⟩ := curveDivisorHeightEstimates M E C e c C₀
  obtain ⟨n,pn,threshold⟩ := curveWeightedThreshold M (ε/2) pd
  obtain ⟨D0,d1,prime⟩ := curveWeightedGoodPrime u (ε/2) pd
  let G := max 1 (E*C)
  have g1 : 1≤G := le_max_left ..
  have gp := zero_lt_one.trans_le g1
  have dp := zero_lt_one.trans_le d1
  have npos : 0<(n:ℝ) := by exact_mod_cast pn
  refine ⟨D0*G*n,by positivity,?_⟩
  filter_upwards [height,threshold,eventually_gt_atTop (1:ℝ)] with X heights cut one P lo hi K _ _ D a b F cap linear pb S finite rows slices
  let Y := X*P^(-2/5:ℝ)
  have xp := zero_lt_one.trans one
  have pp := xp.trans_le lo
  have y1 : 1≤Y := by
    have neg := Real.rpow_le_rpow_of_nonpos pp hi (by norm_num : (-2/5:ℝ)≤0)
    rw [←Real.rpow_mul xp.le] at neg
    rw [show (5/2:ℝ)*(-2/5)= -1 by norm_num,Real.rpow_neg_one] at neg
    change 1≤X*P^(-2/5:ℝ)
    calc
      _ = X*X⁻¹ := (mul_inv_cancel₀ xp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left neg xp.le
  let R := (G*Y)^(1/(b:ℝ))
  have bp : 0<(b:ℝ) := by exact_mod_cast pb
  have gy := one_le_mul_of_one_le_of_one_le g1 y1
  have r1 : 1≤R := Real.one_le_rpow gy (by positivity)
  have rb : R^b=G*Y := by
    dsimp only [R]
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans gy),one_div_mul_cancel bp.ne',Real.rpow_one]
  obtain ⟨M0,z,nz,size,budget,charge⟩ := curveSinglePoleModulusCount T D σ θ μ m hμ hm ℓ C₀ F linear pb E C X P S finite _ rows slices
  obtain ⟨mh,_,uh⟩ := heights P lo hi a b (by omega) (by omega)
  have xd := Real.rpow_pos_of_pos xp (ε/2)
  obtain ⟨q,qp,cop,low,up⟩ := prime X (R*X^(ε/2)) one (le_mul_of_one_le_left xd.le r1) M0 nz
    (by rw [Real.rpow_natCast]; exact size.trans mh)
  let U := E*(C*P^(1/5:ℝ))
  let V := E*(C*Y)
  have Ule : U≤X^2 := (show U≤curveParameterHeight E C X P from (le_max_left ..).trans (le_max_right ..)).trans uh
  have Vle : V≤R^b := by rw [rb]; dsimp only [V]; rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans y1)
  have estimate := charge q n qp.pos cop ((cut b pb (by omega) U V R (mul_nonneg e (mul_nonneg c (Real.rpow_nonneg pp.le _)))
    Ule (mul_nonneg e (mul_nonneg c (zero_le_one.trans y1))) Vle r1).trans_le (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans r1) xd.le) low _))
  have rg : R≤G*Y^(1/(b:ℝ)) := by
    dsimp only [R]
    rw [Real.mul_rpow gp.le (zero_le_one.trans y1)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans y1) _)
    calc
      _ ≤ G^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le g1 ((div_le_one bp).mpr (by exact_mod_cast pb))
      _ = G := Real.rpow_one _
  calc
    (S.ncard:ℝ) ≤ (z:ℝ)*((q:ℝ)*n) := by exact_mod_cast estimate
    _ ≤ X^(ε/2)*((D0*(R*X^(ε/2)))*n) := mul_le_mul budget (mul_le_mul_of_nonneg_right up npos.le) (by positivity) xd.le
    _ ≤ X^(ε/2)*((D0*((G*Y^(1/(b:ℝ)))*X^(ε/2)))*n) := by gcongr
    _ = D0*G*n*Y^(1/(b:ℝ))*X^ε := by rw [show ε=ε/2+ε/2 by ring,Real.rpow_add xp]; ring_nf

end
end SquareFreeQuintic
