/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Grid.ConjugateGridSample
public import SquareFreeQuintic.Determinant.Grid.PairedGridAnalytic
public import SquareFreeQuintic.Determinant.Taylor.PairedFiltration

/-! The filtered determinant on the actual five-dimensional direction cell. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset MvPolynomial Matrix Metric OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- The boundary powers are extracted once. The remaining five variables
have weights w,w,w,w,1−ξ. -/
def ambientWindowSaving (length order : ℕ) (ξ w : ℝ) : ℝ :=
  let q := 1/(5:ℝ)
  let c := 1/(120*w^4*(1-ξ))
  ξ*(order:ℝ)+((c⁻¹)^q*(length:ℝ)^(q+1)/(q+1)-(length:ℝ)*(4*w+(1-ξ)+2))

/-- An ambient determinant estimate for filtered evaluation columns.
Its constant can depend on the fixed chart and prescribed columns. -/
theorem ambientFilteredGridDeterminant {a b ℓ : ℕ}
    (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsUnit A.det) (θ : Fin 5 → ℂ) (ne : θ 0 ≠ θ 1)
    (C₀ : ℝ) (hC : 1 ≤ C₀) (e : Fin ℓ → FilteredSectionIndex 5 a b)
    (menu : ∀ i, e i ∈ filteredSectionMenu 5 a b) (ξ w : ℝ) (nonneg : 0 ≤ ξ) (small : ξ < 1) (wp : 0 < w) :
    let L := pairedBoundarySection θ 0 1
    let P := fun i => L^(e i).1.val * filteredSectionMonomial (e i)
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) →
      ∀ (base : PairedDirectionPoint A B θ C₀) (pts : Fin ℓ → PairedDirectionPoint A B θ C₀),
      (∀ i, directionGridCell M (pts i).left = directionGridCell M base.left) →
      (∀ i, 0 ≤ (pts i).z ∧ (pts i).z ≤ 1/X) →
      ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _) (P j)).det‖ ≤
        C*X^(-ambientWindowSaving ℓ (∑ j, (e j).1.val) ξ w) := by
  classical
  intro L P
  let idx := Function.Embedding.refl (Fin 5)
  let W : Option (Fin 4) → ℝ := Option.elim' (1-ξ) (fun _ => w)
  let S := closedBall (0 : Option (Fin 4) → ℂ) (max 1 (C₀^2))
  let lift := MvPolynomial.map (σ := Fin 5 ⊕ Fin 5) (C : ℂ →+* MvPolynomial (Option (Fin 4)) ℂ)
  have undo (p : Option (Fin 4) → ℂ) (Q : BiPoly 5) : map (eval p) (lift Q) = Q := by
    ext m
    simp [lift,coeff_map]
  have restore (p : Option (Fin 4) → ℂ) (j : Fin ℓ) :
      map (eval p) (((MvPolynomial.map (C : ℂ →+* MvPolynomial (Option (Fin 4)) ℂ))
        (pairedBoundarySection (θ ∘ idx) 0 1))^(e j).1.val *
        lift (filteredSectionMonomial (e j))) = P j := by
    change map (eval p) ((lift (pairedBoundarySection (θ ∘ idx) 0 1))^(e j).1.val *
      lift (filteredSectionMonomial (e j))) = P j
    simp only [map_mul,map_pow,undo]
    rfl
  have weightPos (k : Option (Fin 4)) : 0 < W k := by
    cases k <;> simp [W,wp,sub_pos.mpr small]
  obtain ⟨R,rp,box⟩ := pairedTaylorBox A B hA θ C₀ hC idx
  obtain ⟨H,K,hH,kp,model⟩ := pairedFilteredDeterminant (A := A) (B := B) (θ := θ)
    hC idx rfl 1 ne (fun i => X (some i)) (X none) (fun j => (e j).1.val)
    (fun j => lift (filteredSectionMonomial (e j))) S (isCompact_closedBall ..) (fun _ => R) a b
    (fun p _ j => by rw [restore]; exact filteredSectionDegree θ 0 1 (e j) (menu j))
  refine ⟨1+K*((ℓ:ℝ)*H)^ℓ,by positivity,?_⟩
  intro X M hx mesh base pts cells times
  let center (i : Fin 4) := directionRatios A (integralDirection base.left) (idx i.succ)
  let p : Option (Fin 4) → ℂ := Option.elim' ((X^(-ξ):ℝ):ℂ) center
  have hp : p ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left ..))]
    intro i
    cases i with
    | none =>
      change ‖((X^(-ξ):ℝ):ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
      exact (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr nonneg)).trans (le_max_left ..)
    | some i => exact (balancedRatioBounds hC base.leftBalance (idx i.succ)).2.trans (le_max_right ..)
  let v := fun i => ((X^ξ*(pts i).z : ℝ) : ℂ)
  have boxes i := box (pts i) base M X w ξ hx mesh (cells i) (times i).1 (times i).2
  obtain ⟨G,mass,extract⟩ := model p hp
  have time : ∀ i, eval p (MvPolynomial.X none)*v i = (pts i).z := fun i => by
    rw [eval_X]
    change ((X^(-ξ):ℝ):ℂ)*((X^ξ*(pts i).z:ℝ):ℂ) = _
    exact (boxes i).1
  let z i := pairedTaylorVariables (pts i) idx center (v i)
  have det := extract X ξ (zero_lt_one.trans_le hx) (eval_X ..) pts v time
  simp only [restore,eval_X] at det
  change ‖(Matrix.of fun i j => pairedTaylorValue (pts i) idx (P j)).det‖ ≤
    K*X^(-ξ*(∑ j, (e j).1.val : ℕ))*‖(Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m).det‖ at det
  have raw := freeTaylorDeterminant W weightPos (fun _ => R) (fun _ => zero_le_one.trans rp) H hH ℓ
    X hx G mass z (fun i j => (boxes i).2 j)
  have prod : ∏ i, W i = w^4*(1-ξ) := by simp [W,Fintype.prod_option,mul_comm]
  have sum : ∑ i, W i = 4*w+(1-ξ) := by simp [W,Fintype.sum_option,add_comm]
  simp only [Fintype.card_option,Fintype.card_fin,show 4+1=5 from rfl,show Nat.factorial 5=120 from rfl,
    Nat.cast_ofNat,prod,sum] at raw
  calc
    _ ≤ K*X^(-ξ*(∑ j, (e j).1.val : ℕ))*‖(Matrix.of fun i j => ∑' m, taylorTerm (G j) (z i) m).det‖ := det
    _ ≤ _ := mul_le_mul_of_nonneg_left raw (mul_nonneg kp.le (Real.rpow_nonneg (zero_le_one.trans hx) _))
    _ = (K*((ℓ:ℝ)*H)^ℓ)*X^(-ambientWindowSaving ℓ (∑ j, (e j).1.val) ξ w) := by
      rw [ambientWindowSaving,neg_add,Real.rpow_add (zero_lt_one.trans_le hx)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hx) _)

/-- A single constant for the normalized matrices at all embeddings of the
coefficient field and for the entire finite menu at the chosen bidegree. -/
theorem conjugateAmbientGridBound {K : Type} [Field K] [NumberField K] {a b ℓ : ℕ}
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (left right : Fin 5) (balance ξ w : ℝ) (bp : 0 < balance) (nonneg : 0 ≤ ξ) (small : ξ < 1) (wp : 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M : ℕ), 1 ≤ X → X^w ≤ (M:ℝ) →
      ∀ (μ n₀ : ℕ) (α₀ β₀ : 𝓞 K) (n : Fin ℓ → ℕ) (α β : Fin ℓ → 𝓞 K),
      X ≤ n₀ → balancedIntegralInput T θ μ balance (n₀,α₀,β₀) →
      integralGridAxis T α₀ = left → integralGridAxis T β₀ = right →
      (∀ i, X ≤ n i ∧ balancedIntegralInput T θ μ balance (n i,α i,β i)) →
      (∀ i, integralGridAxis T (α i) = left ∧ integralGridAxis T (β i) = right) →
      (∀ i, directionGridCell M (integralGridDirection T (α i) left) =
        directionGridCell M (integralGridDirection T α₀ left)) →
      ∀ (e : Fin ℓ → FilteredSectionIndex 5 a b), (∀ i, e i ∈ filteredSectionMenu 5 a b) →
      ∀ (σ : gridCoefficientField K →+* ℂ), 2*‖σ (gridFieldEmbeddings T 0 (θ:K))‖ < X →
      ‖(conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 e
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β).det‖ ≤
        C*X^(-ambientWindowSaving ℓ (∑ j, (e j).1.val) ξ w) := by
  classical
  choose B one sample using fun σ => conjugateGridSample T σ balance bp
  let Menu := Fin ℓ → ↥(filteredSectionMenu 5 a b)
  let E := (gridCoefficientField K →+* ℂ) × Menu
  have estimates (q : E) :=
    ambientFilteredGridDeterminant (integralGridMatrix (conjugateIntegralChart T q.1) left)
      (integralGridMatrix (conjugateIntegralChart T q.1) right) (integralGridMatrixUnit _ _)
      (fun i => q.1 (gridFieldEmbeddings T i (θ:K)))
      ((gridConjugateRootsInjective T θ model q.1).ne (by decide)) (B q.1) (one q.1)
      (fun i => (q.2 i).val) (fun i => (q.2 i).property) ξ w nonneg small wp
  choose C cp estimate using estimates
  refine ⟨1+∑ q, C q,add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun q _ => (cp q).le)),?_⟩
  intro X M hx mesh μ n₀ α₀ β₀ n α β x₀ bal₀ ax₀ bx₀ inputs axes cells e menu σ big
  obtain ⟨base,_,baseLeft,_,_,_⟩ := sample σ θ μ n₀ α₀ β₀ left right ax₀ bx₀ (big.trans_le x₀) bal₀
  choose pts time lp rp la rb using fun i => sample σ θ μ (n i) (α i) (β i) left right
    (axes i).1 (axes i).2 (big.trans_le (inputs i).1) (inputs i).2
  let q : E := (σ,fun i => ⟨e i,menu i⟩)
  have bound := estimate q X M hx mesh base pts (fun i => by rw [lp i,baseLeft]; exact cells i) (fun i => by
    rw [time i]
    exact ⟨by positivity,one_div_le_one_div_of_le (zero_lt_one.trans_le hx) (inputs i).1⟩)
  have matrix : (Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _)
      ((pairedBoundarySection (fun k => σ (gridFieldEmbeddings T k (θ:K))) 0 1)^(e j).1.val *
        filteredSectionMonomial (e j))) =
      conjugateFilteredMatrix T θ σ (Function.Embedding.refl _) 0 1 e
        (fun _ => Fin.elim0) (fun _ => Fin.elim0) α β := by
    ext i j
    simp only [pairedTaylorValue,conjugateFilteredMatrix,Matrix.of_apply,Fintype.prod_empty,mul_one,one_mul]
    rw [la i,rb i]
    rfl
  change ‖(Matrix.of fun i j => pairedTaylorValue (pts i) (Function.Embedding.refl _)
      ((pairedBoundarySection (fun k => σ (gridFieldEmbeddings T k (θ:K))) 0 1)^(e j).1.val *
        filteredSectionMonomial (e j))).det‖ ≤ _ at bound
  rw [matrix] at bound
  have size : C q ≤ ∑ p, C p := single_le_sum (fun p _ => (cp p).le) (mem_univ q)
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans hx) _))

end
end SquareFreeQuintic
