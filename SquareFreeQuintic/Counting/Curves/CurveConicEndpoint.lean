/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicBoundary
public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicRows
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveInfinityFunctional
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveMultiplePoles
public import SquareFreeQuintic.Counting.Windows.Curves.CurveGridClass

/-! The uniform two-factor count at the quadratic curve leaves. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Every nonempty conic certificate has a denominator with two distinct
geometric roots. A pure power would put both distinct boundary directions
over the unique root of its linear factor. -/
theorem curveConicPoleCertificate {L K : Type} [Field L] [NumberField L] [Field K] [Algebra ℂ K]
    (T : IntegralEmbeddingChart L 5) (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ)
    (ann : ℓ 1=0) (fixed : C₀= -((μ:ℤ)*ℓ θ))
    (D : Branch K) (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) (F : CurveParameterForms 2 (d 1)) (H : ℝ) (cover : curveFormsCover T D F)
    {w : ℕ×ℕ} (row : CurveParameterRow T θ μ m F H w) (cert : CurveDivisorCertificate T θ μ m ℓ C₀ F H) :
    CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curveTwoGeometricPoles G (2*2+d 1)) := by
  rcases curvePoleCertificates T θ μ m ℓ C₀ F H row cert with good | single
  · exact good
  have slices := curveSinglePoleSlices T θ μ m ℓ C₀ F H ann fixed (by omega) single
  obtain ⟨_,_,point⟩ := curveSinglePoleInfinityPoint D T θ μ m ℓ ann C₀ F H _ cover slices
  obtain ⟨x,y,x',y',pt,pt',bd,bd',different⟩ := curveConicDistinctBoundary D rank d mixed two small
  obtain ⟨l,_,hx,_⟩ := point x y pt bd
  obtain ⟨r,_,hx',_⟩ := point x' y' pt' bd'
  apply (different ((l:ℂ)/(r:ℂ)) ?_).elim
  rw [hx,hx',smul_smul,div_mul_cancel₀ _ r.ne_zero]

/-- A single constant and scale threshold bound the
original ordered pairs on every moving (2,2)
or (2,3) branch throughout the prime window. -/
theorem curveConicEndpoint {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 0≤A) (hC : 0≤C) (pos : 0<ε) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d → d 0=2 → 2≤d 1 → d 1≤3 →
      ((curvePairs D σ θ μ m A C X P).ncard:ℝ)≤B*X^ε := by
  by_cases degree : 3≤f.natDegree
  · obtain ⟨T,E,ℓ,C₀,one,ord,ann,_,fixed,_,boxes⟩ := curveConicOriginalDivisor f degree θ model σ μ m hμ hm A C hA hC
    obtain ⟨B,bp,cost⟩ := curveGeometricCountPolynomialHeight f θ model σ μ m 3 hμ hm A C ε hA pos T 13 ord ℓ C₀
    refine ⟨max 35 B,lt_of_lt_of_le bp (le_max_right ..),?_⟩
    filter_upwards [boxes,cost,curveConicWindowHeight E C (zero_le_one.trans one) hC,eventually_ge_atTop (1:ℝ)] with X data count size oneX P lo hi K _ _ D d eqn rank mixed two low small
    let S := curvePairs D σ θ μ m A C X P
    let H := 36*(curveParameterHeight E C X P)^6
    have scale : 1≤X^ε := Real.one_le_rpow oneX pos.le
    have few (h : S.ncard≤35) : (S.ncard:ℝ)≤ max 35 B*X^ε := by
      exact (show (S.ncard:ℝ)≤35 by exact_mod_cast h).trans ((le_max_left ..).trans
        (le_mul_of_one_le_right (le_trans (by norm_num : (0:ℝ)≤35) (le_max_left ..)) scale))
    rcases data P lo D eqn rank d mixed two (by omega) small with short | ⟨F,cover,rows,cert⟩
    · exact few (by dsimp only [S]; omega)
    rcases S.eq_empty_or_nonempty with empty | ⟨w,hw⟩
    · exact few (by rw [empty]; simp)
    obtain ⟨row⟩ := rows w hw
    have poles := curveConicPoleCertificate T θ μ m ℓ C₀ ann fixed D rank d mixed two small F H cover row cert
    have h := count P lo hi D eqn F (by decide) small H (by dsimp [H]; positivity) (size P lo hi) rows poles
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans scale))
  · refine ⟨1,one_pos,Filter.Eventually.of_forall fun X P lo hi K _ _ D d eqn => ?_⟩
    exact (degree (by rw [←eqn,D.quintic.1]; decide)).elim


/-- The quadratic leaf estimate on the actual ordered pairs of every grid
cell and paired residue class in the low and middle windows. -/
theorem curveConicGridClassBound {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 0≤A) (hC : 0≤C) (pos : 0<ε) :
    ∃ B : ℝ,0<B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
      D.f=f → Algebra.trdeg ℂ K=1 → MixedDegrees D 1 d → d 0=2 → 2≤d 1 → d 1≤3 →
      ∀ (T : IntegralEmbeddingChart L 5) (mesh : ℕ) (l r : Fin 5) (c v : Fin 4 → ℤ)
        (S : Finset ℕ) (base : PrimitiveGridBlock × PrimitiveGridBlock),
      ((curveGridClassPairs T D σ θ μ m A C X P mesh l r c v S base).ncard:ℝ)≤B*X^ε := by
  obtain ⟨B,bp,bound⟩ := curveConicEndpoint f θ model σ μ m hμ hm A C ε hA hC pos
  refine ⟨B,bp,?_⟩
  filter_upwards [bound] with X cost P lo hi K _ _ D d eqn rank mixed two low small T mesh l r c v S base
  have sub : curveGridClassPairs T D σ θ μ m A C X P mesh l r c v S base⊆curvePairs D σ θ μ m A C X P := by
    rintro w ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt,_⟩
    exact ⟨wl,wh,wp,pl,ph,α,β,inc,norm,ht,pt⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard sub (curvePairsFinite ..))).trans (cost P lo hi D d eqn rank mixed two low small)

end
end SquareFreeQuintic
