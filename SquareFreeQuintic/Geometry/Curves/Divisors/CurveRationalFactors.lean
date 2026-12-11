/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveOriginalDivisor
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveDivisorHeight
public import TauCeti.NumberTheory.Divisors
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-! The two rational linear factors case of the divisor count. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter OAI.QuarticPowerFree MvPolynomial
open scoped NumberField
noncomputable section

/-- The denominator has two distinct rational zero directions, expressed by
integral linear divisors with independent coefficient vectors. -/
def curveTwoRationalFactors (G : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ a b c d : ℤ, a*d-b*c≠0 ∧ C a*X 0+C b*X 1∣G ∧ C c*X 0+C d*X 1∣G

/-- Two independent integral linear factors give a finite menu for all
parameters. Their coefficients and the multiplicities are unrestricted. -/
theorem curveRationalFactorParameters (G : MvPolynomial (Fin 2) ℤ) (M : ℤ) (nz : M≠0)
    (a b c d : ℤ) (det : a*d-b*c≠0)
    (left : C a*X 0+C b*X 1∣G) (right : C c*X 0+C d*X 1∣G) :
    ∃ Z : Finset (ℤ × ℤ), Z.card≤(2*M.natAbs.divisors.card)^2 ∧
      ∀ s t : ℤ,eval ![s,t] G∣M → (s,t)∈Z := by
  classical
  let linear (w : ℤ × ℤ) := (a*w.1+b*w.2,c*w.1+d*w.2)
  have inj : Function.Injective linear := by
    rintro ⟨s,t⟩ ⟨u,v⟩ eqn
    obtain ⟨l,r⟩ : a*s+b*t=a*u+b*v ∧ c*s+d*t=c*u+d*v := Prod.mk.inj eqn
    have x : (a*d-b*c)*(s-u)=0 := by linear_combination d*l-b*r
    have y : (a*d-b*c)*(t-v)=0 := by linear_combination a*r-c*l
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left det)) (sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left det))
  let menu := M.divisors ×ˢ M.divisors
  let Z := linear ⁻¹' (menu : Set (ℤ×ℤ))
  have finite : Z.Finite := menu.finite_toSet.preimage inj.injOn
  refine ⟨finite.toFinset,?_,?_⟩
  · have n := Set.ncard_le_ncard_of_injOn (s := Z) (t := (menu : Set _)) linear (fun _ hz => hz) inj.injOn menu.finite_toSet
    simpa only [Set.Finite.coe_toFinset,←Set.ncard_coe_finset,Set.Finite.coe_toFinset] using
      (show Z.ncard≤(2*M.natAbs.divisors.card)^2 from n.trans_eq (by simp [menu,Int.card_divisors,pow_two]))
  · intro s t dvd
    apply finite.mem_toFinset.mpr
    have test (x y : ℤ) (factor : C x*X 0+C y*X 1∣G) : x*s+y*t∈M.divisors := by
      apply Int.mem_divisors.mpr
      exact ⟨(show x*s+y*t∣eval ![s,t] G by simpa using map_dvd (eval ![s,t]) factor).trans dvd,nz⟩
    exact mem_product.mpr ⟨test a b left,test c d right⟩

/-- Any finite menu of primitive parameter representatives gives at most five
original pairs per representative. This also works when the linear block is
the cofactor block. -/
theorem curvePairsAtParameters {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (hA : 0≤A) :
    ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K),D.f=f →
    ∀ (T : IntegralEmbeddingChart L 5), (∀ i x,T.σ i x=σ i x) → ∀ {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ)
    (Z : Finset (ℤ×ℤ)),let S := curvePairs D σ θ μ m A C X P
      (∀ u∈S,∃ r : CurveParameterRow T θ μ m F H u,(r.s,r.t)∈Z) → S.ncard≤5*Z.card := by
  classical
  filter_upwards [curveFiniteLeftDirections f θ model σ μ m hμ hm A C hA] with X cap P lo K _ _ D eqn T ord a b F H Z S rows
  let label := Fintype.equivFinOfCardEq (show Fintype.card ↥Z=Z.card by simp)
  let dir (j : Fin Z.card) := T.A.mulVec (fun i => eval ![((label.symm j).val.1:ℂ),((label.symm j).val.2:ℂ)] (F.left i))
  apply (cap P lo D eqn Z.card dir S Set.Subset.rfl ?_).2
  intro u hu
  obtain ⟨r,z⟩ := rows u hu
  have nz : r.α≠0 := by
    intro dead
    have h := r.normA
    exact (Nat.mul_ne_zero hu.2.2.1.ne_zero hm.ne') (by simpa [dead] using h.symm)
  let tag : ↥Z := ⟨(r.s,r.t),z⟩
  refine ⟨label tag,r.α,r.cA,nz,r.scaleA,r.normA,fun i => ?_⟩
  have prop : (fun i => (T.coord r.α i:ℂ))=r.cA • (fun i => eval ![(r.s:ℂ),(r.t:ℂ)] (F.left i)) := funext r.left
  have rep := T.embedding r.α
  rw [prop,Matrix.mulVec_smul] at rep
  symm
  simpa only [dir,Equiv.symm_apply_apply,tag,ord,Pi.smul_apply,smul_eq_mul] using congrFun rep i

/-- Uniform original-pair count for two rational factors when the common
integer is at most X^e in absolute value. B and the scale threshold precede
the moving forms, the curve and all P≥X. -/
theorem curveRationalPoleCount {L : Type} [Field L] [NumberField L] (f : IntPoly) (θ : 𝓞 L) (model : RootModel f θ)
    (σ : Fin 5 ≃ (L →ₐ[ℚ] ℂ)) (μ m : ℕ) (hμ : 0 < μ) (hm : 0 < m) (A C : ℝ) (hA : 0≤A) (e : ℕ)
    (ε : ℝ) (pos : 0<ε) : ∃ B : ℝ,0 < B ∧ ∀ᶠ X : ℝ in atTop,∀ P : ℝ,X≤P →
    ∀ {K : Type} [Field K] [Algebra ℂ K] (D : Branch K),D.f=f →
    ∀ (T : IntegralEmbeddingChart L 5), (∀ i x,T.σ i x=σ i x) → ∀ {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ)
      (G : MvPolynomial (Fin 2) ℤ) (M : ℤ), M≠0 → |(M:ℝ)|≤X^e →
      curveTwoRationalFactors G →
      let S := curvePairs D σ θ μ m A C X P
      (∀ u∈S,∃ r : CurveParameterRow T θ μ m F H u,eval ![r.s,r.t] G∣M) →
        (S.ncard:ℝ)≤B*X^ε := by
  let δ := ε/((e:ℝ)+1)
  have pd : 0<δ := div_pos pos (by positivity)
  obtain ⟨C₀,nc,est⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow 2 pd
  refine ⟨20*C₀,by positivity,?_⟩
  filter_upwards [curvePairsAtParameters f θ model σ μ m hμ hm A C hA,eventually_ge_atTop (1:ℝ)]
    with X cap one P lo K _ _ D eqn T ord a b F H G M nz size factors S rows
  obtain ⟨a₀,b₀,c₀,d₀,det,first,second⟩ := factors
  obtain ⟨Z,zCard,cover⟩ := curveRationalFactorParameters G M nz a₀ b₀ c₀ d₀ det first second
  have count := cap P lo D eqn T ord F H Z (fun u hu => by
    obtain ⟨r,div⟩ := rows u hu
    exact ⟨r,cover r.s r.t div⟩)
  have le : (S.ncard:ℝ)≤5*(2*(M.natAbs.divisors.card:ℝ))^2 := by
    exact_mod_cast count.trans (Nat.mul_le_mul_left _ zCard)
  have absM : (M.natAbs:ℝ)=|(M:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have lower : (M.natAbs:ℝ)^δ≤X^ε := by
    have base : (M.natAbs:ℝ)≤X^((e:ℝ)+1) := by
      rw [absM]
      exact size.trans (by rw [Real.rpow_add_one (by linarith : X≠0),Real.rpow_natCast]; exact le_mul_of_one_le_right (by positivity) one)
    have power := Real.rpow_le_rpow (Nat.cast_nonneg M.natAbs) base pd.le
    rwa [←Real.rpow_mul (zero_le_one.trans one),show ((e:ℝ)+1)*δ=ε from mul_div_cancel₀ _ (by positivity)] at power
  have ds := est M.natAbs (Int.natAbs_ne_zero.mpr nz)
  calc
    (S.ncard:ℝ) ≤ _ := le
    _ = 20*(M.natAbs.divisors.card:ℝ)^2 := by ring
    _ ≤ 20*(C₀*(M.natAbs:ℝ)^δ) := by linarith
    _ ≤ (20*C₀)*X^ε := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left lower (by positivity)

/-- Two rational linear factors of the denominator give a count bound
from the divisor certificate. The height bounds for both coordinate
blocks control the resultant exponents throughout the prime range. -/
theorem curveRationalCertificateCount {L : Type} [Field L] [NumberField L]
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
      CurveDivisorCertificate T θ μ m ℓ C₀ F H curveTwoRationalFactors →
      (S.ncard:ℝ)≤B*X^ε := by
  obtain ⟨u,power⟩ := curveDivisorHeightPower D₀ E C e hC C₀
  obtain ⟨B,positive,count⟩ := curveRationalPoleCount f θ model σ μ m hμ hm A C hA u ε pos
  refine ⟨B,positive,?_⟩
  filter_upwards [power,count] with X height cap P lo hi K _ _ D eqn a b F ha hb S H rows cert
  obtain ⟨U,V,cU,cV,RA,RB,_,_,_,_,_,_,nz,size,factors,all⟩ := cert
  apply cap P lo D eqn T ord F H (curveParameterDenominator T ℓ U V) (C₀*RA^2*RB) nz
    (size.trans (height P lo hi a b ha hb)) factors
  intro w hw
  obtain ⟨r⟩ := rows w hw
  exact ⟨r,(all w r).2.2.2⟩

end
end SquareFreeQuintic
