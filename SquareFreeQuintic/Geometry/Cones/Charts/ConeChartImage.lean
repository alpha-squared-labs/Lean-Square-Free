/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Cones.Charts.ConeChart
public import SquareFreeQuintic.Geometry.Cones.Charts.ConeScaling
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The second independent scale in the evaluation kernel of the paired projection. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial
noncomputable section

private theorem scaleParameterKernel {A B F : Type*} [CommRing A] [CommRing B] [IsDomain B] [Field F]
    (f : A →+* B) (j : B[X] →+* F) (ji : Function.Injective j) {s : B} (sn : s ≠ 0)
    (Q : A) (ker : ∀ H, f H = 0 ↔ Q ∣ H) (H : A[X]) :
    eval₂RingHom ((j.comp C).comp f) (j (C s*X)) H = 0 ↔ C Q ∣ H := by
  let m := (aeval (R := B) (C s*X)).toRingHom.comp (mapRingHom f)
  have he : eval₂RingHom ((j.comp C).comp f) (j (C s*X)) = j.comp m := by
    apply Polynomial.ringHom_ext
    · intro x; simp [m]
    · simp [m]
  rw [he,RingHom.comp_apply,map_eq_zero_iff j ji]
  change (H.map f).comp (C s*X) = 0 ↔ _
  rw [comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_iff_ne_zero.mpr sn),C_dvd_iff_dvd_coeff]
  constructor
  · intro zero i
    exact (ker _).mp (by simpa using congrArg (fun p : B[X] => p.coeff i) zero)
  · intro dvd
    ext i
    simpa using (ker _).mpr (dvd i)

private def scaleTower {K : Type*} [Field K] : MvPolynomial Bool K →+* K[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) (fun b => if b then X else C X)

private theorem scaleTower_injective {K : Type*} [Field K] :
    Function.Injective (scaleTower (K := K)) := by
  let back := eval₂RingHom (eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial Bool K)
    (MvPolynomial.X false)) (MvPolynomial.X true)
  have id : back.comp scaleTower = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [scaleTower,back]
    · intro b; cases b <;> simp [scaleTower,back]
  exact Function.LeftInverse.injective (fun p => DFunLike.congr_fun id p : Function.LeftInverse back scaleTower)

/-- In the localized incidence ring the image of a branch has one nonzero
equation. Its polynomial in n and the left coordinates already generates
the kernel after adjoining the independent right cone scale. -/
theorem pairedOpenChartEquation {K : Type*} [Field K] [Algebra ℂ K] {h : ℕ}
    (θ : Fin 5 → ℂ) (ι : Fin h ↪ Fin 5) (o j : Fin h) (hn : θ (ι j) ≠ θ (ι o))
    (a b : Fin h → K) (n m : K) (ha : ∀ i, a i ≠ 0) (hm : m ≠ 0)
    (row : ∀ i, m*a i^2*b i = n-algebraMap ℂ K (θ (ι i)))
    (Q : MvPolynomial (Fin (h+1)) ℂ) (qn : Q ≠ 0)
    (ker : ∀ H, MvPolynomial.aeval (Fin.cases (C n) (fun i => C (a i)*X)) H = 0 ↔ Q ∣ H) :
    ∃ G : coneChartRing θ ι o j, G ≠ 0 ∧ ∀ p,
      coneScaleEval a b p = 0 ↔ G ∣ coneChartMap θ ι o j p := by
  let F := FractionRing K[X][X]
  let k := algebraMap K[X][X] F
  have ki : Function.Injective k := IsFractionRing.injective _ _
  let inc := (k.comp C).comp C
  let c := inc.comp (algebraMap ℂ K)
  let A (i : Fin h) := k (C (C (a i)*X))
  let B (i : Fin h) := k (C (C (b i))*X)
  let N := inc n
  let s : K[X] := C m⁻¹*X^2
  let T := k (C s*X)
  have sn : s ≠ 0 := mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hm)) (pow_ne_zero _ X_ne_zero)
  have tn : T ≠ 0 := (map_ne_zero_iff k ki).mpr (mul_ne_zero (C_ne_zero.mpr sn) X_ne_zero)
  have an (i) : A i ≠ 0 := (map_ne_zero_iff k ki).mpr (C_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr (ha i)) X_ne_zero))
  have coords (i) : A i^2*B i = (N-c (θ (ι i)))*T := by
    have id : a i^2*b i = (n-algebraMap ℂ K (θ (ι i)))*m⁻¹ := by
      rw [← row, mul_assoc m, mul_right_comm, mul_inv_cancel₀ hm, one_mul]
    dsimp only [A,B,N,c,T,inc,s,RingHom.comp_apply]
    simp only [← map_pow,← map_mul,← map_sub]
    apply congrArg k
    rw [show (C ((C (a i)*X)^2)*(C (C (b i))*X) : K[X][X]) =
      C (C (a i^2*b i)*X^2)*X by simp [map_mul,map_pow]; ring]
    rw [id]
    simp [map_sub,map_mul]; ring
  let ev := (MvPolynomial.aeval (R := ℂ) (Fin.cases (C n) (fun i => C (a i)*X))).toRingHom
  have inner : MvPolynomial.eval₂Hom c (Fin.cases N A) = (k.comp C).comp ev := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [c,inc,ev,IsScalarTower.algebraMap_apply ℂ K K[X]]
    · intro i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [ev,N,inc,A]
  have principal (H) : coneParameterEval c A N T H = 0 ↔ C Q ∣ H := by
    rw [coneParameterEval,inner]
    exact scaleParameterKernel ev k ki sn Q ker H
  obtain ⟨G,gn,gen⟩ := coneChartKernelGenerator θ ι o j c A B N T hn an tn coords Q qn principal
  refine ⟨G,gn,fun p => Iff.trans ?_ (gen p)⟩
  have actual : (k.comp scaleTower).comp (coneScaleEval a b) = MvPolynomial.eval₂Hom c (Sum.elim A B) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [coneScaleEval,scaleTower,c,inc]
    · rintro (i|i) <;> simp [coneScaleEval,scaleTower,A,B]
  rw [← actual,RingHom.comp_apply]
  exact (map_eq_zero_iff (k.comp scaleTower) (ki.comp scaleTower_injective)).symm

end
end SquareFreeQuintic
