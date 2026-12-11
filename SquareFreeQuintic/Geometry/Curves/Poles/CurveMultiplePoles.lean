/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveGeometricPoles
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveRationalFactors
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveDenominatorCoefficients

/-! The two-distinct-geometric-zeros branch on the actual curvePairs. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset OAI.QuarticPowerFree NumberField MvPolynomial
open scoped NumberField
noncomputable section

private theorem houseLinearValue (K : Type) [Field K] [NumberField K] (a b : 𝓞 K) (s t : ℤ)
    (X : ℝ) (two : 2≤X) (r rowPower : ℕ) (ha : house (a:K)≤X^r) (hb : house (b:K)≤X^r)
    (hs : |(s:ℝ)|≤X^rowPower) (ht : |(t:ℝ)|≤X^rowPower) :
    house ((a*s+b*t:𝓞 K):K)≤X^(r+rowPower+1) := by
  have bound (c : 𝓞 K) (j : ℤ) (hc : house (c:K)≤X^r) (hj : |(j:ℝ)|≤X^rowPower) :
      house ((c:K)*(j:K))≤X^r*X^rowPower := by
    apply (house_mul_le ..).trans
    rw [house_intCast,Int.cast_abs]
    exact mul_le_mul hc hj (abs_nonneg _) (by positivity)
  change house ((algebraMap (𝓞 K) K) (a*s+b*t))≤_
  rw [map_add,map_mul,map_mul,map_intCast,map_intCast]
  calc
    _ ≤ _ := house_add_le ..
    _ ≤ X^r*X^rowPower+X^r*X^rowPower := add_le_add (bound a s ha hs) (bound b t hb ht)
    _ = (X^r*X^rowPower)*2 := by ring
    _ ≤ (X^r*X^rowPower)*X := by gcongr
    _ = _ := by simp [pow_succ,pow_add,mul_assoc]

/-- If a denominator has two distinct complex projective zeros, the original
pairs contribute O(X^ε) uniformly over the whole prime window. The
splitting field and its coefficients are constructed after the curve. -/
theorem curveGeometricCountPolynomialHeight {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m D₀ : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 0≤A) (pos : 0<ε)
    (T : IntegralEmbeddingChart L 5) (rowPower : ℕ) (ord : ∀ i x,T.σ i x=σ i x)
    (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K), D.f=f →
      ∀ {a b : ℕ} (F : CurveParameterForms a b), a≤D₀ → b≤D₀ →
      let S := curvePairs D σ θ μ m A C X P
      ∀ H : ℝ,0≤H → H≤X^rowPower →
      (∀ u∈S, Nonempty (CurveParameterRow T θ μ m F H u)) →
      CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curveTwoGeometricPoles G (2*a+b)) →
      (S.ncard:ℝ)≤B*X^ε := by
  classical
  obtain ⟨u,heights⟩ := curveDivisorPolynomialHeight D₀ rowPower C₀
  obtain ⟨W,wp,coeff⟩ := curveDenominatorCoeffBound T ℓ
  let N := 3*D₀
  let v := 1+3*u
  let r := v*(N+1)+1
  let g := max (v*N+u) (r+rowPower+1)
  obtain ⟨B,bp,split⟩ := curveSplittingFactorParameters N.factorial g ε pos
  refine ⟨5*B,by positivity,?_⟩
  filter_upwards [heights,curvePairsAtParameters f θ model σ μ m hμ hm A C hA,
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (W*((N:ℝ)+1)^2)]
    with X Hbounds five two constant P lo hi K _ _ D eqn a b F ha hb S H hH rowHeight rows cert
  obtain ⟨U,V,c₁,c₂,RA,RB,_,_,_,_,sizes,hom,nz,Mbound,poles,all⟩ := cert
  let G := curveParameterDenominator T ℓ U V
  let M := C₀*RA^2*RB
  let n := 2*a+b
  have nN : n≤N := by dsimp [n,N]; omega
  have one : 1≤X := by linarith
  have xp := zero_le_one.trans one
  obtain ⟨rightHeight,blockHeight⟩ := Hbounds H hH rowHeight a b ha hb
  have ms : |(M:ℝ)|≤X^u := Mbound.trans rightHeight
  have denom (i) : |((MvPolynomial.aeval ![Polynomial.X,1] G : Polynomial ℤ).coeff i:ℝ)|≤X^v := by
    have le := coeff U V n (X^u) (by positivity) (fun i j => ⟨(sizes i j).1.trans ((le_max_left ..).trans blockHeight),
      (sizes i j).2.trans ((le_max_right ..).trans blockHeight)⟩) hom i
    have factor : W*((n:ℝ)+1)^2≤X := (show W*((n:ℝ)+1)^2≤W*((N:ℝ)+1)^2 by gcongr).trans constant
    exact le.trans ((mul_le_mul_of_nonneg_right factor (by positivity)).trans_eq (by dsimp [v]; rw [pow_add,pow_one]; ring))
  obtain ⟨K',_,_,l₁,l₂,l₃,l₄,k,fd,det,live,ks,houseB,div⟩ :=
    curveGeometricPoleForms G n hom poles (X^v) (one_le_pow₀ one) denom
  have mag : (X^v)^(n+1)+1≤X^r := calc
    _ ≤ (X^v)^(N+1)+(X^v)^(N+1) := add_le_add (pow_le_pow_right₀ (one_le_pow₀ one) (by omega)) (one_le_pow₀ (one_le_pow₀ one))
    _ ≤ (X^v)^(N+1)*X := by nlinarith [mul_le_mul_of_nonneg_left two (show 0≤(X^v)^(N+1) by positivity)]
    _ = _ := by rw [←pow_mul]; rfl
  have upper : |((k*M:ℤ):ℝ)|≤X^g := calc
    _ = |(k:ℝ)| * |(M:ℝ)| := by rw [Int.cast_mul,abs_mul]
    _ ≤ (X^v)^N*X^u := mul_le_mul (ks.trans (pow_le_pow_right₀ (one_le_pow₀ one) nN)) ms (abs_nonneg _) (by positivity)
    _ = X^(v*N+u) := by rw [pow_add X (v*N) u,pow_mul X v N]
    _ ≤ _ := pow_le_pow_right₀ one (le_max_left ..)
  have absM : ((k*M).natAbs:ℝ)=|((k*M:ℤ):ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  obtain ⟨Z,card,cover⟩ := split X one K' (fd.trans (Nat.factorial_le nN)) (k*M).natAbs
    (Int.natAbs_ne_zero.mpr (mul_ne_zero live nz)) (absM.trans_le upper) l₁ l₂ l₃ l₄ det
  have table (w : 𝓞 K') (h : w∈[l₁,l₂,l₃,l₄]) := (houseB w h).trans mag
  have signed (w : 𝓞 K') (h : w∣((k*M:ℤ):𝓞 K')) : w∣((k*M).natAbs:𝓞 K') := by
    rw [Nat.cast_natAbs]
    rcases abs_choice (k*M) with hpos|hneg
    · rwa [hpos]
    · rwa [hneg,Int.cast_neg,dvd_neg]
  have count := five P lo D eqn T ord F H Z (fun w hw => by
    obtain ⟨row⟩ := rows w hw
    obtain ⟨dl,dr⟩ := div M row.s row.t (all w row).2.2.2
    have height (l l' : 𝓞 K') (bot : l∈[l₁,l₂,l₃,l₄]) (top : l'∈[l₁,l₂,l₃,l₄]) :=
      (houseLinearValue K' l l' row.s row.t X two r rowPower (table l bot) (table l' top)
        (row.parameter_bound.1.trans rowHeight) (row.parameter_bound.2.trans rowHeight)).trans (pow_le_pow_right₀ one (le_max_right (v*N+u) _))
    exact ⟨row,cover row.s row.t (signed _ dl) (signed _ dr) (height _ _ (by simp) (by simp)) (height _ _ (by simp) (by simp))⟩)
  calc
    (S.ncard:ℝ) ≤ 5*(Z.card:ℝ) := by exact_mod_cast count
    _ ≤ 5*(B*X^ε) := by gcongr
    _ = _ := by ring

/-- If a denominator has two distinct complex projective zeros, the original
pairs contribute O(X^ε) uniformly over the whole prime window. The
splitting field and its coefficients are constructed after the curve. -/
theorem curveGeometricCertificateCount {L : Type} [Field L] [NumberField L]
    (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ) (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ))
    (μ m D₀ : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C ε : ℝ) (hA : 0≤A) (hC : 0≤C) (pos : 0<ε)
    (T : IntegralEmbeddingChart L 5) (E : ℝ) (e : 0≤E) (ord : ∀ i x,T.σ i x=σ i x)
    (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K), D.f=f →
      ∀ {a b : ℕ} (F : CurveParameterForms a b), a≤D₀ → b≤D₀ →
      let S := curvePairs D σ θ μ m A C X P
      let H := curveParameterHeight E C X P
      (∀ u∈S, Nonempty (CurveParameterRow T θ μ m F H u)) →
      CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curveTwoGeometricPoles G (2*a+b)) →
      (S.ncard:ℝ)≤B*X^ε := by
  obtain ⟨B,bp,count⟩ := curveGeometricCountPolynomialHeight f θ model σ μ m D₀ hμ hm A C ε hA pos T 2 ord ℓ C₀
  obtain ⟨_,bound⟩ := curveDivisorHeightEstimates D₀ E C e hC C₀
  refine ⟨B,bp,?_⟩
  filter_upwards [count,bound] with X cost heights P lo hi K _ _ D hf a b F ha hb
  exact cost P lo hi D hf F ha hb _ (zero_le_one.trans (le_max_left ..)) (heights P lo hi a b ha hb).2.2


end
end SquareFreeQuintic
