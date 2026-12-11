/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Poles.CurveSinglePoleForm
public import SquareFreeQuintic.Geometry.Curves.Divisors.CurveDivisorHeight
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
public import TauCeti.NumberTheory.Divisors

/-! Primitive single-pole coordinates and the divisor slices of the original rows. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Finset MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

variable {L : Type} [Field L] [NumberField L] (T : IntegralEmbeddingChart L 5)
variable (θ : 𝓞 L) (μ m : ℕ) (ℓ : 𝓞 L →ₗ[ℤ] ℤ) (C₀ : ℤ) {a b : ℕ} (F : CurveParameterForms a b) (H : ℝ)

/-- Any arithmetic row guarantees a nonzero denominator. In the complementary
case to two distinct geometric zeros, the original certificate has a pure power. -/
theorem curvePoleCertificates {w : ℕ×ℕ} (row : CurveParameterRow T θ μ m F H w)
    (cert : CurveDivisorCertificate T θ μ m ℓ C₀ F H) :
    CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curveTwoGeometricPoles G (2*a+b)) ∨
    CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curvePrimitivePolePower G (2*a+b)) := by
  obtain ⟨U,V,x,y,RA,RB,nx,ny,l,r,size,hom,nz,bound,_,all⟩ := cert
  let G := curveParameterDenominator T ℓ U V
  by_cases two : curveTwoGeometricPoles G (2*a+b)
  · exact Or.inl ⟨U,V,x,y,RA,RB,nx,ny,l,r,size,hom,nz,bound,two,all⟩
  have live : G≠0 := by
    intro dead
    exact (all w row).2.2.1 (by change eval ![row.s,row.t] G=0; rw [dead,map_zero])
  exact Or.inr ⟨U,V,x,y,RA,RB,nx,ny,l,r,size,hom,nz,bound,curveSinglePoleForm G _ hom live two,all⟩

/-- The five signed divisors specify s', both evaluation contents and both
integral scale numerators. The free parameter t' is integral and the inverse
coordinate change is unimodular. -/
def CurvePoleSlices (count : ℕ → Prop := fun _ => True) : Prop :=
  ∃ (U V : Fin 5 → MvPolynomial (Fin 2) ℤ) (x y : ℂ) (A B C D k M : ℤ) (Z : Finset (Fin 5 → ℤ)),
    x≠0 ∧ y≠0 ∧ (∀ i,map (Int.castRingHom ℂ) (U i)=MvPolynomial.C x*F.left i) ∧
      (∀ i,map (Int.castRingHom ℂ) (V i)=MvPolynomial.C y*F.right i) ∧ A*D-B*C=1 ∧ k≠0 ∧
      curveParameterDenominator T ℓ U V=MvPolynomial.C k*(MvPolynomial.C A*X 0+MvPolynomial.C B*X 1)^(2*a+b) ∧ M≠0 ∧
      |(M:ℝ)|≤curveDivisorHeightBound a b H C₀ ∧ Z.card≤(2*M.natAbs.divisors.card)^5 ∧ count Z.card ∧
      (∀ z∈Z,∀ i,z i∣M ∧ z i≠0) ∧
      ∀ w (row : CurveParameterRow T θ μ m F H w), ∃ z∈Z, ∃ t' : ℤ,
        row.s=D*z 0-B*t' ∧ row.t= -C*z 0+A*t' ∧
        (∀ i,z 1*T.coord row.α i=z 3*eval ![D*z 0-B*t',-C*z 0+A*t'] (U i)) ∧
        (∀ i,z 2*T.coord row.β i=z 4*eval ![D*z 0-B*t',-C*z 0+A*t'] (V i))

theorem curveSinglePoleSlices (one : ℓ 1=0) (fixed : C₀= -((μ:ℤ)*ℓ θ)) (positive : 0<2*a+b)
    (cert : CurveDivisorCertificate T θ μ m ℓ C₀ F H (fun G => curvePrimitivePolePower G (2*a+b))) :
    CurvePoleSlices T θ μ m ℓ C₀ F H := by
  classical
  obtain ⟨U,V,x,y,RA,RB,nx,ny,l,r,_,_,nz,bound,⟨A,B,k,cop,nk,power⟩,all⟩ := cert
  obtain ⟨C,D,det,inverse⟩ := curveSinglePoleCoordinates A B cop
  let M := C₀*RA^2*RB
  let Z := Fintype.piFinset (fun _ : Fin 5 => M.divisors)
  have member (z : Fin 5 → ℤ) : z∈Z ↔ ∀ i,z i∣M := by simp [Z,Fintype.mem_piFinset,Int.mem_divisors,nz,M]
  refine ⟨U,V,x,y,A,B,C,D,k,M,Z,nx,ny,l,r,det,nk,power,nz,bound,?_,trivial,fun z hz i => ?_,?_⟩
  · simp [Z,Fintype.card_piFinset,Int.card_divisors]
  · exact ⟨(member z).mp hz i,fun van => nz (zero_dvd_iff.mp (van ▸ (member z).mp hz i))⟩
  intro w row
  let v := ![row.s,row.t]
  let gA := univ.gcd fun i => eval v (U i)
  let gB := univ.gcd fun i => eval v (V i)
  obtain ⟨cA,left⟩ := curveIntegralProjectiveScale (T.coord row.α) (fun i => eval v (U i))
    (curveIntegralRowCross U F.left _ _ _ _ _ l row.left)
  obtain ⟨cB,right⟩ := curveIntegralProjectiveScale (T.coord row.β) (fun i => eval v (V i))
    (curveIntegralRowCross V F.right _ _ _ _ _ r row.right)
  obtain ⟨dA,dB,_,dG⟩ := all w row
  have dprod : C₀*gA^2*gB∣M := mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd dA 2)) dB
  have value := curveParameterDenominatorValue T ℓ one θ row.α row.β μ w.1 row.incidence U V v gA gB cA cB left right
  rw [←fixed] at value
  have scales : cA^2*cB*eval v (curveParameterDenominator T ℓ U V)∣M := value ▸ dprod
  let s' := A*row.s+B*row.t
  let t' := C*row.s+D*row.t
  have first : s'∣M := by
    rw [power] at dG
    simp only [map_mul,map_pow,map_add,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one] at dG
    exact (dvd_mul_of_dvd_right (dvd_pow_self s' positive.ne') k).trans dG
  let z : Fin 5 → ℤ := ![s',gA,gB,cA,cB]
  have inZ : z∈Z := by
    rw [member]
    intro i
    fin_cases i
    · exact first
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self gA (by decide : 2≠0)) C₀) gB).trans dprod
    · exact (dvd_mul_left gB _).trans dprod
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self cA (by decide : 2≠0)) cB) _).trans scales
    · exact (dvd_mul_of_dvd_left (dvd_mul_left cB _) _).trans scales
  obtain ⟨hs,ht⟩ := inverse row.s row.t
  refine ⟨z,inZ,t',hs.symm,ht.symm,?_,?_⟩
  · rw [show D*z 0-B*t'=row.s from hs,show -C*z 0+A*t'=row.t from ht]
    simpa [z,gA,v] using left
  · rw [show D*z 0-B*t'=row.s from hs,show -C*z 0+A*t'=row.t from ht]
    simpa [z,gB,v] using right

/-- The five divisor choices together cost at most X^η for any positive η.
The threshold precedes the moving forms, the prime segment and all slices. -/
theorem curveSinglePoleSliceBudget (d : ℕ) (E C : ℝ) (e : 0≤E) (c : 0≤C) (η : ℝ) (pos : 0<η) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, X≤P → P≤X^(5/2:ℝ) →
      ∀ {a b : ℕ} (F : CurveParameterForms a b), a≤d → b≤d →
      let H := curveParameterHeight E C X P
      CurvePoleSlices T θ μ m ℓ C₀ F H →
      CurvePoleSlices T θ μ m ℓ C₀ F H (fun k => (k:ℝ)≤X^η) := by
  obtain ⟨u,heights⟩ := curveDivisorHeightPower d E C e c C₀
  let δ := (η/2)/((u:ℝ)+1)
  have half : 0<η/2 := by linarith
  have pd : 0<δ := div_pos half (by positivity)
  obtain ⟨W,wp,divs⟩ := TauCeti.exists_pos_card_divisors_pow_le_rpow 5 pd
  filter_upwards [heights,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop half).eventually_ge_atTop (32*W)]
    with X heights one grow P lo hi a b F ha hb H slices
  obtain ⟨U,V,x,y,A,B,C,D,k,M,Z,nx,ny,l,r,det,nk,power,nz,size,card,_,menu,rows⟩ := slices
  refine ⟨U,V,x,y,A,B,C,D,k,M,Z,nx,ny,l,r,det,nk,power,nz,size,card,?_,menu,rows⟩
  have xv := zero_lt_one.trans_le one
  have mBound : (M.natAbs:ℝ)≤X^u := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact size.trans (heights P lo hi a b ha hb)
  have small : (M.natAbs:ℝ)^δ≤X^(η/2) := by
    have big : (M.natAbs:ℝ)≤X^((u:ℝ)+1) := mBound.trans (by
      rw [Real.rpow_add_one xv.ne',Real.rpow_natCast]; exact le_mul_of_one_le_right (by positivity) one)
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) big pd.le
    rwa [←Real.rpow_mul xv.le,show ((u:ℝ)+1)*δ=η/2 from mul_div_cancel₀ _ (by positivity)] at h
  calc
    (Z.card:ℝ) ≤ (2*(M.natAbs.divisors.card:ℝ))^5 := by exact_mod_cast card
    _ = 32*(M.natAbs.divisors.card:ℝ)^5 := by ring
    _ ≤ 32*(W*(M.natAbs:ℝ)^δ) := by gcongr; exact divs _ (Int.natAbs_ne_zero.mpr nz)
    _ ≤ (X^(η/2))*(X^(η/2)) := by rw [←mul_assoc]; exact mul_le_mul grow small (by positivity) (by positivity)
    _ = X^η := by rw [←Real.rpow_add xv]; congr 1; ring

end
end SquareFreeQuintic
