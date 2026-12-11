/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.CofactorTaylorBranch
public import SquareFreeQuintic.Determinant.Taylor.TaylorBinomial

/-! The original conjugate direction coordinates as absolutely convergent series. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Matrix
open scoped Classical
noncomputable section
local notation "V" => Option (Fin 4)

private theorem constantTaylor {σ : Type*} [Fintype σ] (c : ℂ) (R : σ → ℝ) :
    let F := MvPowerSeries.C (σ := σ) c
    Summable (taylorMajorant F R) ∧ (∑' m, taylorMajorant F R m) = ‖c‖ ∧
      ∀ z : σ → ℂ, (∑' m, taylorTerm F z m) = c := by
  simpa only [MvPowerSeries.monomial_zero_eq_C_apply,Finsupp.zero_apply,pow_zero,prod_const_one,mul_one]
    using taylorSeriesMonomial (0 : σ →₀ ℕ) c R

private theorem variableTaylor {σ : Type*} [Fintype σ] (i : σ) (R : σ → ℝ) :
    let F := MvPowerSeries.X (R := ℂ) i
    Summable (taylorMajorant F R) ∧ (∑' m, taylorMajorant F R m) = R i ∧
      ∀ z : σ → ℂ, (∑' m, taylorTerm F z m) = z i := by
  classical
  have powers {K : Type} [CommMonoid K] (z : σ → K) : (∏ j, z j^(Finsupp.single i (1:ℕ) j)) = z i := by
    rw [prod_eq_single_of_mem i (mem_univ i) (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj,pow_zero])]
    simp
  simpa only [MvPowerSeries.X_def,powers,norm_one,one_mul] using taylorSeriesMonomial (Finsupp.single i 1) 1 R

/-- On common left and right direction cells, both blocks of conjugate
ratios have series in the time and the four right offsets. The polydisc
and the mass bound precede the choice of reference point and sample. -/
theorem cofactorTaylorCoordinateSeries {A B : Matrix (Fin 5) (Fin 5) ℂ} (θ : Fin 5 → ℂ)
    (C₀ : ℝ) (hC : 1 ≤ C₀) :
    ∃ r H : ℝ, 0 < r ∧ 0 ≤ H ∧ ∀ base : PairedDirectionPoint A B θ C₀,
      ∃ G : (Fin 5 ⊕ Fin 5) → MvPowerSeries V ℂ,
        (∀ j, Summable (taylorMajorant (G j) (fun _ => r)) ∧ (∑' m, taylorMajorant (G j) (fun _ => r) m) ≤ H) ∧
        ∀ p : PairedDirectionPoint A B θ C₀,
        let u := directionRatios A (integralDirection p.left)
        let x := directionRatios B (integralDirection p.right)
        let z := fibreTaylorVariables (directionRatios B (integralDirection base.right)) x 0 p.z
        (∀ v, ‖z v‖ ≤ r) →
        (∀ i, dist (u i) (directionRatios A (integralDirection base.left) i) ≤ 1/(4*C₀)) →
        ∀ j, (∑' m, taylorTerm (G j) z m) = Sum.elim u x j := by
  obtain ⟨r,hr,thetaBound,spaceBound,branches⟩ := cofactorTaylorChartBranch (A := A) (B := B) θ C₀ hC
  let R : V → ℝ := fun _ => r
  have pos (v : V) : 0 ≤ R v := hr.le
  obtain ⟨Hp,hp,plus⟩ := taylorBinomialFactor (σ := V) (1/2)
  obtain ⟨Hm,hm,minus⟩ := taylorBinomialFactor (σ := V) (-(1/2))
  let L := C₀*((Hp*Hm)*Hm)
  let U := C₀^2+r
  have hl : 0 ≤ L := by dsimp [L]; positivity
  have hu : 0 ≤ U := by dsimp [U]; positivity
  let H := 1+L+U
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hL : L ≤ H := by dsimp [H]; linarith
  have hU : U ≤ H := by dsimp [H]; linarith
  have h1 : 1 ≤ H := by dsimp [H]; linarith
  have massNonneg (F : MvPowerSeries V ℂ) : 0 ≤ ∑' m, taylorMajorant F R m := by
    apply tsum_nonneg
    intro m
    exact mul_nonneg (norm_nonneg _) (prod_nonneg fun v _ => pow_nonneg (pos v) _)
  have one := constantTaylor (1:ℂ) R
  refine ⟨r,H,hr,hH,fun base => ?_⟩
  let s := directionRatios B (integralDirection base.right)
  obtain ⟨a,ha,branchValue⟩ := branches base
  have invBound (i : Fin 5) : ‖(s i)⁻¹‖*r ≤ 1/2 := by
    have lower := (balancedRatioBounds hC base.rightBalance i).1
    have inv : ‖(s i)⁻¹‖ ≤ C₀^2 := by
      rw [norm_inv]
      simpa only [one_div,inv_inv] using inv_anti₀ (by positivity : 0 < 1/C₀^2) lower
    exact (mul_le_mul_of_nonneg_right inv hr.le).trans spaceBound
  let P (j : Fin 4) : MvPowerSeries V ℂ := taylorOnePlusCpow none (1/2) (-θ j.succ)
  let Q : MvPowerSeries V ℂ := taylorOnePlusCpow none (-(1/2)) (-θ 0)
  let S (j : Fin 4) : MvPowerSeries V ℂ := taylorOnePlusCpow (some j) (-(1/2)) (s j.succ)⁻¹
  let F (j : Fin 4) := MvPowerSeries.C (a j)*((P j*Q)*S j)
  let E (j : Fin 4) := MvPowerSeries.C (s j.succ)+MvPowerSeries.X (some j)
  have left (j : Fin 4) : Summable (taylorMajorant (F j) R) ∧ (∑' m, taylorMajorant (F j) R m) ≤ L ∧
      ∀ z : V → ℂ, (∀ v, ‖z v‖ ≤ R v) →
      (∑' m, taylorTerm (F j) z m) = a j*cofactorTaylorRootFactor ((-θ j.succ)*z none) ((-θ 0)*z none)
        ((s j.succ)⁻¹*z (some j)) := by
    obtain ⟨pSum,pMass,pValue⟩ := plus none (-θ j.succ) R pos (by simpa only [norm_neg] using thetaBound j.succ)
    obtain ⟨qSum,qMass,qValue⟩ := minus none (-θ 0) R pos (by simpa only [norm_neg] using thetaBound 0)
    obtain ⟨sSum,sMass,sValue⟩ := minus (some j) (s j.succ)⁻¹ R pos (invBound j.succ)
    obtain ⟨pqSum,pqMass,pqValue⟩ := taylorSeriesMul R pos (P j) Q pSum qSum
    have pqBound := pqMass.trans (mul_le_mul pMass qMass (massNonneg Q) hp)
    obtain ⟨pqsSum,pqsMass,pqsValue⟩ := taylorSeriesMul R pos (P j*Q) (S j) pqSum sSum
    have innerBound := pqsMass.trans (mul_le_mul pqBound sMass (massNonneg (S j)) (mul_nonneg hp hm))
    obtain ⟨aSum,aMass,aValue⟩ := constantTaylor (a j) R
    obtain ⟨fSum,fMass,fValue⟩ := taylorSeriesMul R pos _ ((P j*Q)*S j) aSum pqsSum
    refine ⟨fSum,fMass.trans (mul_le_mul (aMass.trans_le (ha j)) innerBound
      (massNonneg ((P j*Q)*S j)) (zero_le_one.trans hC)),fun z box => ?_⟩
    simp only [F,fValue z box,aValue z,pqsValue z box,pqValue z box,cofactorTaylorRootFactor]
    simp only [P,Q,S,pValue z box,qValue z box,sValue z box]
  have right (j : Fin 4) : Summable (taylorMajorant (E j) R) ∧ (∑' m, taylorMajorant (E j) R m) ≤ U ∧
      ∀ z : V → ℂ, (∀ v, ‖z v‖ ≤ R v) → (∑' m, taylorTerm (E j) z m) = s j.succ+z (some j) := by
    obtain ⟨cSum,cMass,cValue⟩ := constantTaylor (s j.succ) R
    obtain ⟨vSum,vMass,vValue⟩ := variableTaylor (some j) R
    obtain ⟨ss,sm,sv⟩ := taylorSeriesAdd R pos _ _ cSum vSum
    refine ⟨ss,sm.trans (add_le_add (cMass.trans_le (balancedRatioBounds hC base.rightBalance j.succ).2) vMass.le),
      fun z box => ?_⟩
    simp only [E,sv z box,cValue z,vValue z]
  let G₁ : Fin 5 → MvPowerSeries V ℂ := Fin.cases (MvPowerSeries.C 1) F
  let G₂ : Fin 5 → MvPowerSeries V ℂ := Fin.cases (MvPowerSeries.C 1) E
  refine ⟨Sum.elim G₁ G₂,?_,?_⟩
  · rintro (i|i)
    · cases i using Fin.cases with
      | zero => exact ⟨one.1,one.2.1.trans_le (by simpa using h1)⟩
      | succ j => exact ⟨(left j).1,(left j).2.1.trans hL⟩
    · cases i using Fin.cases with
      | zero => exact ⟨one.1,one.2.1.trans_le (by simpa using h1)⟩
      | succ j => exact ⟨(right j).1,(right j).2.1.trans hU⟩
  intro p u x z box near j
  cases j with
  | inl i =>
    cases i using Fin.cases with
    | zero => exact (one.2.2 z).trans (balancedDirectionRatioZero hC p.leftBalance).symm
    | succ k => exact ((left k).2.2 z box).trans (branchValue p box near k).symm
  | inr i =>
    cases i using Fin.cases with
    | zero => exact (one.2.2 z).trans (balancedDirectionRatioZero hC p.rightBalance).symm
    | succ k =>
      change (∑' m, taylorTerm (E k) z m) = x k.succ
      have offset : z (some k) = x k.succ-s k.succ :=
        balancedTaylorVariables_some hC p.rightBalance base.rightBalance p.z k
      rw [(right k).2.2 z box,offset]
      ring

end
end SquareFreeQuintic
