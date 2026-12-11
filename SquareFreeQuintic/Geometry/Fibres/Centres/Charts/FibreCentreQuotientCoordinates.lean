/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Transporting a quotient basis when its defining relations move in a fixed finite cutoff. -/

@[expose] public section
namespace SquareFreeQuintic
open Filter Matrix
open scoped Topology
noncomputable section

/-- If every limiting kernel vector is approximable in a fixed coefficient space,
a fixed right inverse provides quotient coordinates converging to the limiting ones.
The moving targets may have different underlying types. -/
theorem fibreCentreQuotientCoordinates {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : ℕ → Type) [∀ n,AddCommGroup (V n)] [∀ n,Module ℂ (V n)]
    (f : ∀ n,(ι → ℂ) →ₗ[ℂ] V n) (q : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (s : (κ → ℂ) →ₗ[ℂ] (ι → ℂ))
    (sectionQ : ∀ v,q (s v)=v)
    (approx : ∀ z,q z=0 → ∃ u : ℕ → (ι → ℂ),(∀ n,f n (u n)=0) ∧ Tendsto u atTop (𝓝 z)) :
    ∃ C : ℕ → ((ι → ℂ) →ₗ[ℂ] (κ → ℂ)),(∀ z,Tendsto (fun n => C n z) atTop (𝓝 (q z))) ∧
      ∀ᶠ n in atTop,∀ z,f n z=f n (s (C n z)) := by
  classical
  let b := Pi.basisFun ℂ ι
  let a (i : ι) := s (q (b i))
  choose u ker lim using fun i => approx (b i-a i) (by simp [a,sectionQ])
  let M (n : ℕ) : Matrix ι ι ℂ := Matrix.of fun i j => (a j+u j n) i
  have conv : Tendsto M atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := a j i)).add (tendsto_pi_nhds.mp (lim j) i)
    simpa only [M,Matrix.of_apply,Pi.add_apply,Pi.sub_apply,add_sub_cancel,b,Pi.basisFun_apply,
      Pi.single_apply,Matrix.one_apply,eq_comm] using h
  have inv := (continuousAt_matrix_inv (1 : Matrix ι ι ℂ) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (by simp))).tendsto.comp conv
  have good : ∀ᶠ n in atTop,IsUnit (M n).det := by
    have h := (continuous_id.matrix_det.tendsto (1 : Matrix ι ι ℂ)).comp conv
    simpa only [Function.comp_def,id_eq,Matrix.det_one,isUnit_iff_ne_zero] using h.eventually_ne (by simp : (1 : Matrix ι ι ℂ).det≠0)
  let C (n : ℕ) := q.comp (M n)⁻¹.mulVecLin
  refine ⟨C,fun z => ?_,?_⟩
  · have hc : Continuous (fun A : Matrix ι ι ℂ => A.mulVec z) := continuous_id.matrix_mulVec continuous_const
    simpa only [C,LinearMap.comp_apply,Matrix.mulVecLin_apply,inv_one,Matrix.one_mulVec,Function.comp_def] using
      ((q.continuous_of_finiteDimensional.comp hc).tendsto _).comp inv
  · have atBasis (n) : (f n).comp (M n).mulVecLin=((f n).comp s).comp q := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply,b,Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      change f n (a j+u j n)=f n (a j)
      rw [map_add,ker,add_zero]
    filter_upwards [good] with n hn z
    have h := DFunLike.congr_fun (atBasis n) ((M n)⁻¹.mulVec z)
    simpa only [C,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hn,
      Matrix.one_mulVec] using h

end
end SquareFreeQuintic
