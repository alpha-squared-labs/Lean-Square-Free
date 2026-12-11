/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Projections.FibreCentreProjectedConeDegree
public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorDeterminant
import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree

/-! Linear directional jet growth on the coefficient limit of curve bases. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter MvPolynomial OAI.QuarticPowerFree TauCeti
open scoped Topology
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- The degree-`n` sections of the cone span the jets of order less than
`n` in any fixed translated projective chart. -/
theorem fibreCentreSchemeJetRank_le_homogeneous (I : Ideal A₅) (o : Fin 5 → ℂ) (i : Fin 5) (n : ℕ) :
    fibreCentreSchemeJetRank I o i n ≤
      Module.finrank ℂ ((homogeneousSubmodule (Fin 5) ℂ n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap) := by
  let J := fibreCentreSchemeChartIdeal I o i
  let L := J ⊔ fibreCentreOrigin 4 ℂ^n
  let q := Ideal.Quotient.mkₐ ℂ I
  let q' := Ideal.Quotient.mkₐ ℂ L
  let chart := fibreCentreSchemeChartMap o i
  let g := Ideal.Quotient.liftₐ I (q'.comp chart) (fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem chart.toRingHom hp)))
  let U := (homogeneousSubmodule (Fin 5) ℂ n).map q.toLinearMap
  let _ : Module.Finite ℂ (homogeneousSubmodule (Fin 5) ℂ n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have span : (restrictTotalDegree (Fin 4) ℂ n).map q'.toLinearMap = ⊤ := fibreCentreJetSpan J n
  have onto : Function.Surjective (g.toLinearMap.domRestrict U) := by
    intro z
    have mem : z ∈ (restrictTotalDegree (Fin 4) ℂ n).map q'.toLinearMap := by rw [span]; trivial
    obtain ⟨p,hp,rfl⟩ := mem
    let c j := o (i.succAbove j)/o i
    obtain ⟨F,hF,atChart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (p := taylor (-c) p)
      (by simpa only [totalDegree_taylor] using (mem_restrictTotalDegree _ _ _).mp hp)
    refine ⟨⟨q F,⟨F,hF,rfl⟩⟩,?_⟩
    change q' (taylor c (TauCeti.dehomogenize i F)) = q' p
    simp [atChart,taylor_taylor]
  exact LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap.domRestrict U) onto

/-- The single-block homogeneous pieces over a degree-`e` curve have
dimension at most `ne+1`, including degrees before the Hilbert polynomial applies. -/
theorem projectedCurveHilbertUpper {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin 5 → K) (nz : ∀ i, x i ≠ 0) (one : x 0 = 1) (e : ℕ) (curve : projectedDegree x 1 e) :
    ∀ n, biHilbert x (fun _ => 1) n 0 ≤ n*e+1 := by
  let hF := projectedCurveFunctionField x curve
  let F := blockField x
  let v := projectedCurveCoordinate x nz
  let u (i : Fin 5) := (v i : F)
  have normalized : v 0 = 1 := Units.ext (Subtype.ext one)
  have gen : IntermediateField.adjoin ℂ (Set.range u) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,←Set.range_comp]
    rfl
  obtain ⟨d,_,degree,upper,_⟩ := curveCoordinateHilbertBounds hF v normalized gen
  have same : d = e := by
    exact_mod_cast degree.symm.trans (projectedCurveOrderData x nz one e curve).1
  subst d
  intro n
  rw [biHilbertScaledImage F.val F.val.injective u (fun _ => 1) x (fun _ => 1)
    1 1 one_ne_zero one_ne_zero (fun _ => (one_mul _).symm) (fun _ => by simp) n 0 |>.symm]
  rw [biHilbert,biMonomialSpanPowers,pow_zero,mul_one]
  exact upper n

/-- After stabilizing total-degree pieces separately, the same linear jet
bound holds on the possibly nonreduced coefficient limit of curve bases. -/
theorem fibreCurveLimitJetRank {K : ℕ → Type} [∀ j, Field (K j)] [∀ j, Algebra ℂ (K j)]
    (x : ∀ j, Fin 5 → K j) (nz : ∀ j i, x j i ≠ 0) (one : ∀ j, x j 0 = 1)
    (e : ℕ) (curve : ∀ j, projectedDegree (x j) 1 e) (J : Ideal A₅)
    (hom : ∀ P ∈ J, ∀ n, homogeneousComponent n P ∈ J)
    (stable : ∀ n, ∀ᶠ j in atTop, fibreCentreHilbert (fibreCentreSurfaceIdeal (x j)) n = fibreCentreHilbert J n)
    (o : Fin 5 → ℂ) (i : Fin 5) : ∀ n, fibreCentreSchemeJetRank J o i n ≤ n*e+1 := by
  intro n
  cases n with
  | zero => simp [fibreCentreSchemeJetRank,Module.finrank_zero_of_subsingleton]
  | succ n =>
    obtain ⟨j,lower,upper⟩ := ((stable n).and (stable (n+1))).exists
    have atLimit := fibreCentreGradedIncrement J hom n
    have atCurve := fibreCentreGradedIncrement (fibreCentreSurfaceIdeal (x j)) (fibreCentreSurfaceHomogeneous _) n
    dsimp only at atLimit atCurve
    rw [lower,upper,fibreCentreConeBlockHilbert (x j)] at atCurve
    have ranks := Nat.add_left_cancel (atLimit.trans atCurve.symm)
    exact (fibreCentreSchemeJetRank_le_homogeneous J o i (n+1)).trans
      (ranks.trans_le (projectedCurveHilbertUpper (x j) (nz j) (one j) e (curve j) (n+1)))

/-- One time variable of weight one turns linear jet growth on
a curve base into the quadratic weighted cutoff and saving. -/
theorem fibreCurveTaylorCutoffs (H : ℕ → ℕ) (e : ℕ) (rank : ∀ n, H n ≤ n*e+1)
    (w ε : ℝ) (wp : 0 < w) (ep : 0 < ε) :
    let c := ((e:ℝ)+ε)/(2*w)
    let R := fibreTaylorRank H w
    ∃ W : ℝ, 0 ≤ W ∧ ∀ ℓ : ℕ, ∃ Z : Fin ℓ → ℝ,
      (∀ j, (Z j = 0 ∨ 1 ≤ Z j) ∧ R (Z j) ≤ j.val) ∧
      (c⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/((1/2:ℝ)+1)-(ℓ:ℝ)*(W+2) ≤ ∑ j, Z j := by
  intro c R
  have asymptotic : ∀ᶠ n : ℕ in atTop, (H n:ℝ) ≤ ((e:ℝ)+ε)*(n:ℝ)^1 := by
    filter_upwards [eventually_ge_atTop ⌈(1:ℝ)/ε⌉₊] with n large
    have absorb : 1 ≤ (n:ℝ)*ε := (div_le_iff₀ ep).mp (Nat.ceil_le.mp large)
    have bound : (H n:ℝ) ≤ (n:ℝ)*e+1 := by exact_mod_cast rank n
    rw [pow_one]
    linarith
  obtain ⟨W,wn,zero,bound⟩ := fibreTaylorRankUpper H 1 one_pos ((e:ℝ)+ε) w (by positivity) wp asymptotic
  have ranks : ∀ Z : ℝ, 1 ≤ Z → (R Z:ℝ) ≤ c*(Z+W)^2 := by
    simpa only [R,c,Nat.cast_one,pow_one,show (1:ℝ)+1=2 by norm_num,show (1:ℕ)+1=2 from rfl] using bound
  refine ⟨W,wn,fun ℓ => ?_⟩
  obtain ⟨Z,levels,save⟩ := finiteJetCutoffs 2 (by decide) c W (by dsimp [c]; positivity) wn R zero ranks ℓ
  exact ⟨Z,fun j => ⟨(levels j).1,(levels j).2.1⟩,by simpa only [Nat.cast_ofNat] using save⟩

/-- The same moving relations give the quadratic determinant saving for
a curve base. The rank bound applies to the full coefficient limit. -/
theorem fibreCurveLimitTaylorDeterminant (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    (hom : ∀ n P, P ∈ I n → ∀ d, homogeneousComponent d P ∈ I n)
    (e : ℕ) (rank : ∀ n, fibreCentreSchemeJetRank (fibreCentreCoefficientIdeal I) c i n ≤ n*e+1)
    (w ε : ℝ) (wp : 0 < w) (ep : 0 < ε) :
    let d := ((e:ℝ)+ε)/(2*w)
    let q := Option.elim' 1 (fun _ : Fin 4 => w)
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (ℓ : ℕ) (R : Option (Fin 4) → ℝ), (∀ v, 0 < R v) → ∀ H : ℝ, 0 ≤ H →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ X : ℝ, 1 ≤ X → ∀ G : Fin ℓ → MvPowerSeries (Option (Fin 4)) ℂ,
        (∀ b, Summable (taylorMajorant (G b) R) ∧ (∑' a, taylorMajorant (G b) R a) ≤ H) →
        ∀ (t : Fin ℓ → ℂ) (x : Fin ℓ → Fin 5 → ℂ), (∀ a, x a i ≠ 0) →
        (∀ a P, P ∈ I n → eval (x a) P = 0) →
        let z := fun a => fibreTaylorVariables (o n) (x a) i (t a)
        (∀ a v, ‖z a v‖ ≤ R v*X^(-q v)) →
        ‖(Matrix.of fun a b => ∑' m, taylorTerm (G b) (z a) m).det‖ ≤
          C*X^(-((d⁻¹)^(1/2:ℝ)*(ℓ:ℝ)^((1/2:ℝ)+1)/((1/2:ℝ)+1)-(ℓ:ℝ)*(W+2))) := by
  intro d q
  obtain ⟨W,wn,levels⟩ := fibreCurveTaylorCutoffs _ e rank w ε wp ep
  refine ⟨W,wn,fun ℓ R pos H hH => ?_⟩
  obtain ⟨Z,cutoff,save⟩ := levels ℓ
  obtain ⟨C,cp,det⟩ := fibreTaylorMovingDeterminant I o c i lim live hom w wp R pos H hH ℓ Z
    (fun k => (cutoff k).2)
  refine ⟨C,cp,det.mono (fun n bound X hX G columns t x hx points box => ?_)⟩
  exact (bound X hX G columns t x hx points box).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg save)) cp.le)

end
end SquareFreeQuintic
