/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Grid.WindowDeterminant
public import SquareFreeQuintic.Determinant.Grid.IntegralConjugateGrid

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset Filter MvPolynomial NumberField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- The normalized conjugate ratios of an integral representative at a
coefficient-field embedding. The same first conjugate is used across a chart. -/
def gridConjugateRatio (T : IntegralEmbeddingChart K 5) (σ : gridCoefficientField K →+* ℂ)
    (α : 𝓞 K) (i : Fin 5) : ℂ := σ (gridFieldEmbeddings T i (α:K))/σ (gridFieldEmbeddings T 0 (α:K))

/-- The normalized complex matrix in the real determinant estimate,
formed from the very same integral points as the local estimate. -/
def conjugateFilteredMatrix (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) (σ : gridCoefficientField K →+* ℂ)
    {h A B n ℓ : ℕ} (I : Fin h ↪ Fin 5) (o j : Fin h) (e : Fin ℓ → FilteredSectionIndex h A B)
    (u v : Fin ℓ → Fin n → Fin 5) (α β : Fin ℓ → 𝓞 K) : Matrix (Fin ℓ) (Fin ℓ) ℂ :=
  let a := fun i => gridConjugateRatio T σ (α i)
  let b := fun i => gridConjugateRatio T σ (β i)
  let roots := fun k => σ (gridFieldEmbeddings T (I k) (θ:K))
  Matrix.of fun i t => ((∏ k, a i (u t k))*(∏ k, b i (v t k)))*
    eval (Sum.elim (a i ∘ I) (b i ∘ I)) ((pairedBoundarySection roots o j)^(e t).1.val*filteredSectionMonomial (e t))

/-- Identity on the original two integral basis blocks, with both contents
restored. The polynomial columns are fixed over the normal closure. -/
theorem quinticIntegralMinorIdentity (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    {h A B n ℓ : ℕ} (l b : Fin 5) (I : Fin h ↪ Fin 5) (o j : Fin h) (diff : o ≠ j)
    (e : Fin ℓ → FilteredSectionIndex h A B) (menu : ∀ i, e i ∈ filteredSectionMenu h A B)
    (u v : Fin ℓ → Fin n → Fin 5) (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock)
    (s t : Fin ℓ → ℤ) (α β : Fin ℓ → 𝓞 K) (an : ∀ i, α i ≠ 0) (bn : ∀ i, β i ≠ 0)
    (repA : ∀ i k, s i*(pts i).1.val k = T.coord (α i) (Equiv.swap 0 l k))
    (repB : ∀ i k, t i*(pts i).2.val k = T.coord (β i) (Equiv.swap 0 b k)) (σ : gridCoefficientField K →+* ℂ) :
    let P := fun i => integralFieldColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b) I o j (e i) (u i) (v i)
    let M := gridSectionMatrix pts s t P
    let emb := fun k x => σ (gridFieldEmbeddings T k x)
    σ (M.det : gridCoefficientField K) =
      (∏ i, emb 0 (α i:K)^(A+n)*emb 0 (β i:K)^(B+n))*
      (emb (I o) (θ:K)-emb (I j) (θ:K))^(∑ i, (e i).1.val)*(conjugateFilteredMatrix T θ σ I o j e u v α β).det := by
  intro P M emb
  let φ := σ.comp (algebraMap (𝓞 (gridCoefficientField K)) (gridCoefficientField K))
  let x i k := ((s i*(pts i).1.val k : ℤ) : 𝓞 (gridCoefficientField K))
  let y i k := ((t i*(pts i).2.val k : ℤ) : 𝓞 (gridCoefficientField K))
  have values (axis : Fin 5) (a : 𝓞 K) (r : Fin 5 → ℤ)
      (rep : ∀ k, r k = T.coord a (Equiv.swap 0 axis k)) :
      (φ.mapMatrix (integralConjugateMatrix T axis)).mulVec (φ ∘ fun k => (r k : 𝓞 (gridCoefficientField K))) =
        fun k => emb k (a:K) := by
    simpa only [Function.comp_def,map_intCast,rep] using integralConjugateMatrixValue T σ axis a
  have va (i : Fin ℓ) : (φ.mapMatrix (integralConjugateMatrix T l)).mulVec (φ ∘ x i) = fun k => emb k (α i:K) :=
    values l (α i) _ (repA i)
  have vb (i : Fin ℓ) : (φ.mapMatrix (integralConjugateMatrix T b)).mulVec (φ ∘ y i) = fun k => emb k (β i:K) :=
    values b (β i) _ (repB i)
  have nz (z : 𝓞 K) (hz : z ≠ 0) : emb 0 (z:K) ≠ 0 :=
    (map_ne_zero σ).mpr ((map_ne_zero (gridFieldEmbeddings T 0)).mpr (by exact_mod_cast hz))
  have eqn := integralFieldDeterminantInChart φ (integralConjugateMatrix T l) (integralConjugateMatrix T b) I
    (fun k => emb (I k) (θ:K)) o j (fun eq => diff (I.injective (gridConjugateRootsInjective T θ model σ eq)))
    e menu u v x y (fun _ => 0) (fun _ => 0)
  dsimp only at eqn
  simp_rw [va,vb] at eqn
  exact eqn (fun i => nz _ (an i)) (fun i => nz _ (bn i))

/-- Finite-degree joint cutting on the actual integral points. The analytic
input is exclusively the estimate on normalized conjugate matrices. The
strict power gap and its starting scale are uniform across all subsequent
choices, including the good primes and the two dyadic endpoints. -/
theorem quinticWindowMinorVanishes (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    {h A B n ℓ r d : ℕ} (hr : 0 < r) (H J C δ : ℝ) (hH : 0 < H) (hJ : 0 < J) (hC : 0 < C) (gap : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (lo hi saving ρ : ℝ),
      X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      (ℓ:ℝ)*(((A+n:ℕ):ℝ)*(hi/5)+((B+n:ℕ):ℝ)*((5-2*lo)/5))-saving+δ ≤ ρ*monomialWeight r ℓ →
      ∀ (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := d) p base pts) →
      ∀ (l b : Fin 5) (I : Fin h ↪ Fin 5) (o j : Fin h), o ≠ j →
      ∀ (e : Fin ℓ → FilteredSectionIndex h A B), (∀ i, e i ∈ filteredSectionMenu h A B) →
      ∀ (u v : Fin ℓ → Fin n → Fin 5) (s t : Fin ℓ → ℤ) (α β : Fin ℓ → 𝓞 K),
      (∀ i k, s i*(pts i).1.val k = T.coord (α i) (Equiv.swap 0 l k)) →
      (∀ i k, t i*(pts i).2.val k = T.coord (β i) (Equiv.swap 0 b k)) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      (∀ σ : gridCoefficientField K →+* ℂ, ‖(conjugateFilteredMatrix T θ σ I o j e u v α β).det‖ ≤ C*X^(-saving)) →
      (gridSectionMatrix pts s t (fun i => integralFieldColumn (integralConjugateMatrix T l)
        (integralConjugateMatrix T b) I o j (e i) (u i) (v i))).det = 0 := by
  obtain ⟨R,hR,root⟩ := gridConjugateRootBound T θ
  filter_upwards [windowMinorNormCut (L := gridCoefficientField K) (h := h) (A := A) (B := B) (n := n) (ℓ := ℓ)
    (monomialWeight r ℓ) H J R C δ hH hJ hR hC gap] with X cut S prime lo hi saving ρ product margin base pts same
    regular l b I o j diff e menu u v s t α β repA repB ht det
  let P := fun i => integralFieldColumn (integralConjugateMatrix T l) (integralConjugateMatrix T b) I o j (e i) (u i) (v i)
  have upper := cut _ _ _ _ _ product margin (gridSectionMatrix pts s t P) e (by
    intro σ
    let τ := (RingHom.equivRatAlgHom _ ℂ σ).comp (gridFieldEmbeddings T 0)
    have height i := ht i τ
    have ne (a : 𝓞 K) (pos : 0 < ‖τ (a:K)‖) : a ≠ 0 := by rintro rfl; simp at pos
    exact ⟨_,_,_,_,quinticIntegralMinorIdentity T θ model l b I o j diff e menu u v pts s t α β
      (fun i => ne _ (height i).1) (fun i => ne _ (height i).2.1) repA repB σ,
      fun i => (height i).2.2.1,fun i => (height i).2.2.2,root σ _ _,det σ⟩)
  by_contra nz
  exact upper.not_ge (integralFieldColumnNorm hr S prime base pts same regular s t _ _ I o j e menu u v nz)

end
end SquareFreeQuintic
