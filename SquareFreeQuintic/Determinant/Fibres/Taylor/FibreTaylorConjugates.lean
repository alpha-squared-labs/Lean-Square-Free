/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.PairedTaylorDeterminant
public import SquareFreeQuintic.Determinant.Grid.QuinticWindowMinor
public import SquareFreeQuintic.Determinant.Taylor.PairedFiltration

/-! Every embedding uses a permutation of the same reference Taylor chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix MvPolynomial OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

private theorem fibreTaylorPermuteDegree {P : BiPoly 5} {A B : ℕ} (degree : bidegree P A B)
    (π : Equiv.Perm (Fin 5)) : bidegree (rename (Equiv.sumCongr π π) P) A B := by
  classical
  intro m hm
  rw [support_rename_of_injective (Equiv.sumCongr π π).injective] at hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  have permute (k : Fin 5 ⊕ Fin 5) : Finsupp.mapDomain (Equiv.sumCongr π π) s k =
      s ((Equiv.sumCongr π π).symm k) := Finsupp.mapDomain_equiv_apply s k
  refine ⟨?_,?_⟩
  · calc
      _ = ∑ i, s (.inl (π.symm i)) := sum_congr rfl (fun i _ => permute (.inl i))
      _ = _ := (Equiv.sum_comp π.symm (fun i => s (.inl i))).trans (degree s hs).1
  · calc
      _ = ∑ i, s (.inr (π.symm i)) := sum_congr rfl (fun i _ => permute (.inr i))
      _ = _ := (Equiv.sum_comp π.symm (fun i => s (.inr i))).trans (degree s hs).2

variable {K : Type} [Field K] [NumberField K]

private theorem gridConjugateRatioPermute (T : IntegralEmbeddingChart K 5)
    (σ : gridCoefficientField K →+* ℂ) (π : Equiv.Perm (Fin 5))
    (emb : ∀ i x, σ (gridFieldEmbeddings T i x) = T.σ (π i) x)
    (a : 𝓞 K) (nz : gridConjugateRatio T (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom a 0 ≠ 0)
    (i : Fin 5) :
    let ref := (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom
    gridConjugateRatio T σ a i = (gridConjugateRatio T ref a (π 0))⁻¹*gridConjugateRatio T ref a (π i) := by
  have pivot : T.σ 0 (a:K) ≠ 0 := by
    change T.σ 0 (a:K)/T.σ 0 (a:K) ≠ 0 at nz
    exact fun h => nz (by rw [h,zero_div])
  change σ (gridFieldEmbeddings T i (a:K))/σ (gridFieldEmbeddings T 0 (a:K)) =
    (T.σ (π 0) (a:K)/T.σ 0 (a:K))⁻¹*(T.σ (π i) (a:K)/T.σ 0 (a:K))
  rw [emb,emb,← div_eq_inv_mul,div_div_div_cancel_right₀ pivot]

/-- A bound for all fixed column polynomials on one reference grid yields
the bound for the normalized integral minors at every embedding. Relabel
the columns and restore a bounded projective factor in each row. The
constant and the tail are common to the inclusions of all finite menus. -/
theorem fibreTaylorConjugateBounds {A B : Matrix (Fin 5) (Fin 5) ℂ} {roots : Fin 5 → ℂ}
    {C₀ : ℝ} (one : 1 ≤ C₀) (T : IntegralEmbeddingChart K 5) (θ : 𝓞 K) {a b ℓ : ℕ}
    (saving : ℝ) (inside : ℕ → ℝ → PairedDirectionPoint A B roots C₀ → Prop)
    (bound : ∀ P : Fin ℓ → BiPoly 5, (∀ j, bidegree (P j) a b) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : ℝ) (p : Fin ℓ → PairedDirectionPoint A B roots C₀), 1 ≤ X →
        (∀ i, inside n X (p i)) →
        ‖(Matrix.of fun i j => pairedTaylorValue (p i) (Function.Embedding.refl _) (P j)).det‖ ≤ C*X^(-saving)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (X : ℝ) (p : Fin ℓ → PairedDirectionPoint A B roots C₀) (α β : Fin ℓ → 𝓞 K), 1 ≤ X →
      (∀ i, inside n X (p i)) →
      (∀ i, directionRatios A (integralDirection (p i).left) =
        gridConjugateRatio T (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom (α i)) →
      (∀ i, directionRatios B (integralDirection (p i).right) =
        gridConjugateRatio T (IntermediateField.normalClosure ℚ K ℂ).val.toRingHom (β i)) →
      ∀ (rows : Fin ℓ → FilteredSectionIndex 5 a b), (∀ j, rows j ∈ filteredSectionMenu 5 a b) →
      ∀ σ : gridCoefficientField K →+* ℂ,
      ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
        C*X^(-saving) := by
  classical
  let E := (gridCoefficientField K →+* ℂ) × (Fin ℓ → ↥(filteredSectionMenu 5 a b))
  choose π emb using fun σ => gridFieldPermutation T σ
  let rowPoly (q : E) (j : Fin ℓ) :=
    (pairedBoundarySection (fun k => q.1 (gridFieldEmbeddings T k (θ:K))) 0 1)^(q.2 j).val.1.val *
      filteredSectionMonomial (q.2 j).val
  let P (q : E) (j : Fin ℓ) : BiPoly 5 := rename (Equiv.sumCongr (π q.1) (π q.1)) (rowPoly q j)
  have degree (q : E) (j : Fin ℓ) : bidegree (rowPoly q j) a b :=
    filteredSectionDegree _ 0 1 _ (q.2 j).property
  choose C pc tail using fun q : E => bound (P q) (fun j => fibreTaylorPermuteDegree (degree q j) (π q.1))
  let H := (C₀^2)^(a+b)
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le one
  have Hp : 0 < H := by dsimp [H]; positivity
  refine ⟨H^ℓ*(1+∑ q, C q),mul_pos (pow_pos Hp _)
    (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun q _ => (pc q).le)),?_⟩
  filter_upwards [eventually_all.mpr tail] with n stable
  intro X p α β hX samples ra rb rows menu σ
  let q : E := (σ,fun j => ⟨rows j,menu j⟩)
  let x i := directionRatios A (integralDirection (p i).left)
  let y i := directionRatios B (integralDirection (p i).right)
  let u i := (x i (π σ 0))⁻¹
  let v i := (y i (π σ 0))⁻¹
  have cn : 0 < 1/C₀^2 := by positivity
  have posA i k : 0 < ‖x i k‖ := cn.trans_le (balancedRatioBounds one (p i).leftBalance k).1
  have posB i k : 0 < ‖y i k‖ := cn.trans_le (balancedRatioBounds one (p i).rightBalance k).1
  have atα i k : gridConjugateRatio T σ (α i) k = u i*x i (π σ k) := by
    simpa only [u,x,ra i] using gridConjugateRatioPermute T σ (π σ) (emb σ) (α i)
      (ra i ▸ norm_pos_iff.mp (posA i 0)) k
  have atβ i k : gridConjugateRatio T σ (β i) k = v i*y i (π σ k) := by
    simpa only [v,y,rb i] using gridConjugateRatioPermute T σ (π σ) (emb σ) (β i)
      (rb i ▸ norm_pos_iff.mp (posB i 0)) k
  have inverse (z : ℂ) (low : 1/C₀^2 ≤ ‖z‖) : ‖z⁻¹‖ ≤ C₀^2 := by
    have h := inv_anti₀ cn low
    simpa only [one_div,inv_inv,norm_inv] using h
  have rowBound (i : Fin ℓ) : ‖(u i)^a*(v i)^b‖ ≤ H := by
    rw [norm_mul,norm_pow,norm_pow,show H = (C₀^2)^a*(C₀^2)^b by exact pow_add ..]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (inverse _ (balancedRatioBounds one (p i).leftBalance _).1) _)
      (pow_le_pow_left₀ (norm_nonneg _) (inverse _ (balancedRatioBounds one (p i).rightBalance _).1) _)
      (pow_nonneg (norm_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
  have scaled := determinantOfScaledRows
    (conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 rows (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β)
    (Matrix.of fun i j => pairedTaylorValue (p i) (Function.Embedding.refl _) (P q j))
    (fun i => (u i)^a*(v i)^b) H rowBound (by
      intro i j
      simp only [conjugateFilteredMatrix,pairedTaylorValue,Matrix.of_apply,Fintype.prod_empty,one_mul,
        Function.Embedding.refl_apply,Function.comp_def]
      change eval (Sum.elim (gridConjugateRatio T σ (α i)) (gridConjugateRatio T σ (β i))) (rowPoly q j) = _
      rw [funext (atα i),funext (atβ i)]
      have scale := bidegreeEvalScale (rowPoly q j) (degree q j) (x i ∘ π σ) (y i ∘ π σ) (u i) (v i)
      simp only [aeval_eq_eval] at scale
      refine scale.trans ?_
      rw [show P q j = rename (Equiv.sumCongr (π σ) (π σ)) (rowPoly q j) by rfl,eval_rename]
      apply congrArg (fun entry => (u i)^a*(v i)^b*entry)
      apply congrArg (fun point => eval point (rowPoly q j))
      funext k
      cases k <;> rfl)
  have size : C q ≤ (1+∑ k, C k) := le_add_of_nonneg_of_le zero_le_one
    (single_le_sum (fun k _ => (pc k).le) (mem_univ q))
  rw [mul_assoc]
  exact scaled.trans (mul_le_mul_of_nonneg_left
    ((stable q X p hX samples).trans (mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (zero_le_one.trans hX) _)))
    (pow_nonneg Hp.le _))

end
end SquareFreeQuintic
