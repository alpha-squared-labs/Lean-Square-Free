/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Grid.QuinticWindowMinor

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset Filter NumberField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- The integral chart ordered by a chosen embedding of the coefficient
field. The basis of original integral coordinates is common to every chart. -/
def conjugateIntegralChart (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) :
    IntegralEmbeddingChart K 5 := by
  let g i := σ.comp (gridFieldEmbeddings T i).toRingHom
  let π := Classical.choose (gridFieldPermutation T σ)
  have eqn : ∀ i, g i = T.σ (π i) := fun i => RingHom.ext (Classical.choose_spec (gridFieldPermutation T σ) i)
  let f := Equiv.ofBijective g (show Function.Bijective g from
    (funext eqn) ▸ (T.σ.bijective.comp π.bijective))
  refine ⟨f,T.B,T.V,T.compatible,?_⟩
  change (Matrix.of (fun i j => g i (T.V j))).det ≠ 0
  simp_rw [eqn]
  change (T.A.submatrix π id).det ≠ 0
  rw [Matrix.det_permute]
  exact mul_ne_zero (((Equiv.Perm.sign π).isUnit).map (Int.castRingHom ℂ)).ne_zero T.det_ne_zero

/-- Each balanced factorization supplies the analytic grid point at every
embedding of the fixed coefficient field. Its normalized conjugate entries
are the exact ratios in the filtered determinant. -/
theorem conjugateGridSample (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ)
    (B : ℝ) (hB : 0 < B) :
    let U := conjugateIntegralChart T σ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (θ : 𝓞 K) (μ n : ℕ) (α β : 𝓞 K) (l b : Fin 5),
      integralGridAxis T α = l → integralGridAxis T β = b →
      2*‖σ (gridFieldEmbeddings T 0 (θ:K))‖ < n → balancedIntegralInput T θ μ B (n,α,β) →
      ∃ p : PairedDirectionPoint (integralGridMatrix U l) (integralGridMatrix U b)
        (fun k => σ (gridFieldEmbeddings T k (θ:K))) C,
        p.z = 1/(n:ℝ) ∧ p.left = integralGridDirection T α l ∧ p.right = integralGridDirection T β b ∧
        directionRatios (integralGridMatrix U l) (integralDirection p.left) = gridConjugateRatio T σ α ∧
        directionRatios (integralGridMatrix U b) (integralDirection p.right) = gridConjugateRatio T σ β := by
  intro U
  obtain ⟨C,hC,all⟩ := balancedIntegralGridPoint U B hB
  refine ⟨C,hC,?_⟩
  rintro θ μ n α β _ _ rfl rfl hn ⟨eqn,H,J,hH,hJ,bal⟩
  have atU i := bal (T.σ.symm (U.σ i))
  simp only [Equiv.apply_symm_apply] at atU
  obtain ⟨p,lp,rp,time⟩ := all θ μ (n,α,β) hn ⟨eqn,H,J,hH,hJ,atU⟩
  have ratios (a : 𝓞 K) (height : ℝ) (pos : 0 < height) (hb : comparable B ‖U.σ 0 (a:K)‖ height) :
      directionRatios (integralGridMatrix U (integralGridAxis U a))
        (integralDirection (integralGridDirection U a (integralGridAxis U a))) = gridConjugateRatio T σ a := by
    have ne : a ≠ 0 := by
      rintro rfl
      have h := hb.1
      simp at h
      exact (div_pos pos hB).not_ge h
    have nz := integralGridAxisNeZero U a ne
    have nc : (U.coord a (integralGridAxis U a) : ℂ) ≠ 0 := by exact_mod_cast nz
    funext i
    rw [directionRatios,integralGridEmbedding U a _ nz]
    change (_ / _)/(_ / _) = U.σ i (a:K) / U.σ 0 (a:K)
    rw [div_div_div_cancel_right₀ nc]
  exact ⟨p,time,lp,rp,lp ▸ ratios α H hH (atU 0).1,rp ▸ ratios β J hJ (atU 0).2⟩

end
end SquareFreeQuintic
