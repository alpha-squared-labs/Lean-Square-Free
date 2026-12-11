/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Counting.Grids.IntegralGrid
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section
namespace SquareFreeQuintic
open IntermediateField OAI.QuarticPowerFree Matrix Finset
open scoped NumberField
noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- A single coefficient field for all original integral-coordinate sections. -/
abbrev gridCoefficientField (K : Type) [Field K] [NumberField K] :=
  ↥(normalClosure ℚ K ℂ)

instance gridCoefficientNumberField : NumberField (gridCoefficientField K) :=
  NumberField.of_module_finite ℚ (gridCoefficientField K)

/-- The five ordered conjugates in the fixed number field. -/
def gridFieldEmbeddings (T : IntegralEmbeddingChart K 5) :
    Fin 5 ≃ (K →ₐ[ℚ] gridCoefficientField K) :=
  (T.σ.trans (RingHom.equivRatAlgHom K ℂ)).trans (normalClosure.algHomEquiv ℚ K ℂ).symm

/-- Every embedding of the coefficient field permutes the original ordered
conjugates simultaneously on roots, basis elements and both representatives. -/
theorem gridFieldPermutation (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i x, σ (gridFieldEmbeddings T i x) = T.σ (π i) x := by
  let f (i : Fin 5) := T.σ.symm (σ.comp (gridFieldEmbeddings T i).toRingHom)
  have hf : Function.Injective f := by
    intro i j h
    have eqn := T.σ.symm.injective h
    apply (gridFieldEmbeddings T).injective
    apply AlgHom.ext
    intro x
    exact σ.injective (DFunLike.congr_fun eqn x)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun i x =>
    (DFunLike.congr_fun (T.σ.apply_symm_apply (σ.comp (gridFieldEmbeddings T i).toRingHom)) x).symm⟩

/-- Distinct conjugates of the primitive root stay distinct in every chart. -/
theorem gridConjugateRootsInjective (T : IntegralEmbeddingChart K 5) {f : IntPoly}
    (θ : 𝓞 K) (model : RootModel f θ) (σ : gridCoefficientField K →+* ℂ) :
    Function.Injective (fun i => σ (gridFieldEmbeddings T i (θ:K))) := by
  intro i j same
  apply (gridFieldEmbeddings T).injective
  apply AlgHom.ext_of_fieldAdjoin_eq_top model.2.2
  simpa only [Set.eqOn_singleton] using σ.injective same

/-- A fixed bound for every conjugate root difference before choosing any
branch projection, coefficients, pivot labels or complex embedding. -/
theorem gridConjugateRootBound (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (σ : gridCoefficientField K →+* ℂ) (i j : Fin 5),
      ‖σ (gridFieldEmbeddings T i (θ:K))-σ (gridFieldEmbeddings T j (θ:K))‖ ≤ R := by
  let S := ∑ i, ‖T.σ i (θ:K)‖
  have hs : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have each (i : Fin 5) : ‖T.σ i (θ:K)‖ ≤ S := single_le_sum (f := fun j => ‖T.σ j (θ:K)‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  refine ⟨1+2*S,by linarith,fun σ i j => ?_⟩
  obtain ⟨π,emb⟩ := gridFieldPermutation T σ
  rw [emb,emb]
  exact (norm_sub_le ..).trans (by linarith [each (π i),each (π j)])

/-- Conjugate coefficients of the integral basis with its chosen axis placed
first. These basis images are already algebraic integers. -/
def integralConjugateMatrix (T : IntegralEmbeddingChart K 5) (axis : Fin 5) :
    Matrix (Fin 5) (Fin 5) (𝓞 (gridCoefficientField K)) :=
  fun i j => NumberField.RingOfIntegers.mapRingHom (gridFieldEmbeddings T i).toRingHom
    (T.B (Equiv.swap 0 axis j))

/-- At an arbitrary embedding the original two integral matrices become the
two chart matrices with the same row permutation, for every axis choice. -/
theorem integralConjugateMatrixCharts (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ) :
    ∃ π : Equiv.Perm (Fin 5), (∀ i x, σ (gridFieldEmbeddings T i x) = T.σ (π i) x) ∧
      ∀ axis, (σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))).mapMatrix
        (integralConjugateMatrix T axis) = (integralGridMatrix T axis).submatrix π id := by
  obtain ⟨π,eqn⟩ := gridFieldPermutation T σ
  refine ⟨π,eqn,fun axis => ?_⟩
  ext i j
  change σ (gridFieldEmbeddings T i (T.B (Equiv.swap 0 axis j):K)) = T.σ (π i) (T.V _)
  rw [T.compatible,eqn]
  rfl

/-- On unscaled integral coordinates the linear forms give the raw embeddings.
In particular the axes used in the determinant height are actual conjugates. -/
theorem integralConjugateMatrixValue (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ)
    (axis : Fin 5) (α : 𝓞 K) :
    let φ := σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))
    (φ.mapMatrix (integralConjugateMatrix T axis)).mulVec
      (fun j => (T.coord α (Equiv.swap 0 axis j):ℂ)) = fun i => σ (gridFieldEmbeddings T i (α:K)) := by
  obtain ⟨π,emb,charts⟩ := integralConjugateMatrixCharts T σ
  dsimp only
  rw [charts]
  funext i
  rw [emb,← congrFun (T.embedding α) (π i)]
  exact Equiv.sum_comp (Equiv.swap 0 axis) (fun j => T.A (π i) j * (T.coord α j : ℂ))

end
end SquareFreeQuintic
