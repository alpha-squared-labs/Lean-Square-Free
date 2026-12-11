/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveAffineSlices
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveMultiplePoles

/-! Unconditional positive low-degree curve count. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Given integral rows and a divisor certificate, the pair count is `O(X^ε)`
or the degrees satisfy `a = 1` and `b ≥ 4` and the rows admit the single-pole
slices used in the weighted count. -/
theorem curvePoleDegreeDichotomy {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L)
    (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m M : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C ε : ℝ) (hA : 0≤A) (hC : 0≤C) (pos : 0<ε) (T : IntegralEmbeddingChart L 5)
    (E : ℝ) (e : 0≤E) (ord : ∀ i x,T.σ i x=σ i x) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    (ann : ℓ 1=0) (ceq : C₀= -((μ:ℤ)*ℓ θ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K), D.f=f → D.θ=(fun i => σ i (θ:L)) →
      ∀ {a b : ℕ} (F : CurveParameterForms a b), a+b≤M → 0<a → 0<b → (a=1 ∨ b=1) →
      let S := curvePairs D σ θ μ m A C X P
      let H := curveParameterHeight E C X P
      CurveRowsInWindow T D σ θ μ m F E C X P S → CurveDivisorCertificate T θ μ m ℓ C₀ F H →
      (S.ncard:ℝ)≤B*X^ε ∨ (a=1 ∧ 3*a+1≤b ∧ CurvePoleSlices T θ μ m ℓ C₀ F H (fun k => (k:ℝ)≤X^(ε/2))) := by
  obtain ⟨V,vp,multiple⟩ := curveGeometricCertificateCount f θ model σ μ m M hμ hm A C ε hA hC pos T E e ord ℓ C₀
  have budget := curveSinglePoleSliceBudget T θ μ m ℓ C₀ M E C e hC (ε/2) (by linarith)
  let B := max V (3*(M:ℝ))
  have live : 0<B := vp.trans_le (le_max_left ..)
  refine ⟨B,live,?_⟩
  filter_upwards [multiple,budget,eventually_ge_atTop (1:ℝ)] with X multi budget one P lo hi K _ _ D eqn roots a b F cap ha hb linear S H rows cert
  have scale := Real.rpow_nonneg (zero_le_one.trans one) ε
  rcases S.eq_empty_or_nonempty with dead | ⟨w,hw⟩
  · exact Or.inl (by rw [dead,Set.ncard_empty,Nat.cast_zero]; exact mul_nonneg live.le scale)
  obtain ⟨row,_,_⟩ := rows w hw
  rcases curvePoleCertificates T θ μ m ℓ C₀ F H row cert with two | power
  · exact Or.inl ((multi P lo hi D eqn F (by omega) (by omega) (fun u hu => ⟨(rows u hu).choose⟩) two).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) scale))
  · have slices := budget P lo hi F (by omega) (by omega) (curveSinglePoleSlices T θ μ m ℓ C₀ F H ann ceq (by omega) power)
    have distinct : Function.Injective (fun i => σ i (θ:L)) := roots ▸ D.distinct
    obtain ⟨c,count,few|degrees⟩ := curveSinglePoleDegreeAlternative T σ θ distinct μ m hμ hm ℓ C₀ F ha hb H _ slices S
      (curvePairsFinite ..) (fun u => (rows u.val u.property).choose)
    · left
      calc
        (S.ncard:ℝ) ≤ (c:ℝ)*(2*(a:ℝ)+b) := by exact_mod_cast few
        _ ≤ X^ε*(3*(M:ℝ)) := mul_le_mul (count.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith)))
          (by exact_mod_cast (show 2*a+b≤3*M by omega)) (by positivity) scale
        _ ≤ B*X^ε := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right ..) scale
    · exact Or.inr ⟨by omega,degrees,slices⟩

/-- For positive projection degrees with `2 * d 0 + d 1 < 6`, the pair
count is `O(X^ε)` uniformly over the curves and `X ≤ P ≤ X^(5/2)`. -/
theorem curvePositiveSubSixCount {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L)
    (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m)
    (A C ε : ℝ) (hA : 0≤A) (hC : 0≤C) (pos : 0<ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ), D.f=f →
      D.θ=(fun i => σ i (θ:L)) → MixedDegrees D 1 d →
      0<d 0 → 0<d 1 → 2*d 0+d 1<6 →
      ((curvePairs D σ θ μ m A C X P).ncard:ℝ)≤B*X^ε := by
  by_cases degree : 3≤f.natDegree
  · obtain ⟨T,E,ℓ,C₀,one,ord,ann,_,ceq,_,rows⟩ := curveLinearProjectionPairBoundOrDivisorCertificate f degree θ model σ μ m hμ hm A C hA hC
    obtain ⟨V,vp,all⟩ := curvePoleDegreeDichotomy f θ model σ μ m 5 hμ hm A C ε hA hC pos T E (zero_le_one.trans one) ord ℓ C₀ ann ceq
    refine ⟨max 55 V,vp.trans_le (le_max_right ..),?_⟩
    filter_upwards [rows,all,eventually_ge_atTop (1:ℝ)] with X rows classify one P lo hi K _ _ D d eqn roots mixed ha hb small
    have linear : d 0=1 ∨ d 1=1 := by omega
    obtain ⟨F,_,spec,few|cert⟩ := rows P lo D d eqn mixed ha hb linear
    · have num : (curvePairs D σ θ μ m A C X P).ncard≤55 := few.trans (by omega)
      exact (show ((curvePairs D σ θ μ m A C X P).ncard:ℝ)≤55 by exact_mod_cast num).trans ((le_max_left ..).trans
        (le_mul_of_one_le_right (vp.le.trans (le_max_right ..)) (Real.one_le_rpow one pos.le)))
    · rcases classify P lo hi D eqn roots F (by omega) ha hb linear spec cert with good | ⟨_,impossible,_⟩
      · exact good.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans one) _))
      · omega
  · refine ⟨1,one_pos,Eventually.of_forall fun X P _ _ K _ _ D d eqn => ?_⟩
    exact False.elim (degree (by rw [←eqn,D.quintic.1]; decide))

end
end SquareFreeQuintic
