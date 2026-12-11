/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Taylor.Relations.WindowRelationChart
public import SquareFreeQuintic.Determinant.Columns.PairedMultiplicityMargin

@[expose] public section
namespace SquareFreeQuintic
open Matrix Finset Filter MvPolynomial NumberField OAI.QuarticPowerFree
open scoped NumberField
noncomputable section

/-- Finite-degree form of the relation cut on the two original integral
representatives. The geometric inputs are polynomial charts with surviving
weighted terms, actual samples on those charts and the regular local patches.
Both the upper estimate and the lower estimate on the same minor are derived. -/
theorem pairedWindowRelationCut {K : Type} [Field K] [NumberField K] {r A B ℓ d : ℕ} (hr : 0 < r)
    (T : IntegralEmbeddingChart K 5) {f : IntPoly} (θ : 𝓞 K) (model : RootModel f θ)
    (l b : Fin 5) (I : Fin (r+1) ↪ Fin 5) (axis : I 0 = 0) (j : Fin (r+1)) (diff : 0 ≠ j)
    (D : ℝ) (hD : 0 < D) (w : Option (Fin r) → ℝ) (hw : ∀ i, 0 < w i)
    (k : ℕ) (hk : 0 < k) (charts : ∀ σ : gridCoefficientField K →+* ℂ, WindowRelationChart T σ θ I w D)
    (H J δ : ℝ) (hH : 0 < H) (hJ : 0 < J) (gap : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (lo hi ξ ρ : ℝ),
      X^ρ ≤ ((∏ p ∈ S, p : ℕ):ℝ) →
      ∀ (e : Fin ℓ → FilteredSectionIndex (r+1) A B), (∀ i, e i ∈ filteredSectionMenu (r+1) A B) →
      (ℓ:ℝ)*(((A+(k-1):ℕ):ℝ)*(hi/5)+((B+(k-1):ℕ):ℝ)*((5-2*lo)/5)) -
        pairedWindowSaving k ℓ (∑ i, (e i).1.val) ξ D w + δ ≤ ρ*monomialWeight r ℓ →
      ∀ (base : PrimitiveGridBlock × PrimitiveGridBlock) (pts : Fin ℓ → PrimitiveGridBlock × PrimitiveGridBlock),
      (∀ i, pairedResidueClass S base (pts i)) →
      (∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨prime p hp⟩
        goodGridResidue (r := r) (k := d) p base pts) →
      ∀ (u v : Fin k → Fin (k-1) → Fin 5) (label : Fin ℓ → Fin k) (s t : Fin ℓ → ℤ) (α β : Fin ℓ → 𝓞 K),
      (∀ i z, s i*(pts i).1.val z = T.coord (α i) (Equiv.swap 0 l z)) →
      (∀ i z, t i*(pts i).2.val z = T.coord (β i) (Equiv.swap 0 b z)) →
      (∀ i, ∀ τ : K →ₐ[ℚ] ℂ, 0 < ‖τ (α i:K)‖ ∧ 0 < ‖τ (β i:K)‖ ∧
        ‖τ (α i:K)‖ ≤ H*X^(hi/5) ∧ ‖τ (β i:K)‖ ≤ J*X^((5-2*lo)/5)) →
      (∀ σ, windowRelationSample (charts σ) l b X ξ α β) →
      (gridSectionMatrix pts s t (fun i => integralFieldColumn (integralConjugateMatrix T l)
        (integralConjugateMatrix T b) I 0 j (e i) (u (label i)) (v (label i)))).det = 0 := by
  obtain ⟨C,cp,analytic⟩ := conjugateWindowRelationBound (A := A) (B := B) (ℓ := ℓ) hr T θ model l b I axis j
    diff D hD w hw k hk charts
  filter_upwards [quinticWindowMinorVanishes (A := A) (B := B) (n := k-1) (ℓ := ℓ) (h := r+1) (d := d)
    T θ model hr H J C δ hH hJ cp gap,eventually_ge_atTop (1:ℝ)] with X cut hx S prime lo hi ξ ρ primes e menu margin
    base pts same regular u v label s t α β left right heights samples
  exact cut S prime lo hi _ ρ primes margin base pts same regular l b I 0 j diff e menu (u ∘ label) (v ∘ label)
    s t α β left right heights (fun σ => analytic X ξ hx α β e menu u v label σ (samples σ))

/-- Repeating the basis in k blocks multiplies the *entire* Taylor saving
by k, including the finite-order error. -/
theorem pairedWindowSavingBlocks {r : ℕ} (k L order : ℕ) (hk : 0 < k) (ξ D w : ℝ)
    (hw : 0 < w) (hξ : ξ < 1) (hD : 0 < D) :
    let weights : Option (Fin r) → ℝ := Option.elim' (1-ξ) (fun _ => w)
    let q := 1/(r:ℝ)
    let c := D/((r.factorial:ℝ)*w^r*(1-ξ))
    pairedWindowSaving k (k*L) (k*order) ξ D weights =
      (k:ℝ)*(ξ*(order:ℝ)+((c⁻¹)^q*(L:ℝ)^(q+1)/(q+1)-(L:ℝ)*((r:ℝ)*w+(1-ξ)+2))) := by
  intro weights q c
  have ps : ∏ i, weights i = w^r*(1-ξ) := by simp [weights,Fintype.prod_option,mul_comm]
  have ss : ∑ i, weights i = (r:ℝ)*w+(1-ξ) := by simp [weights,Fintype.sum_option,add_comm]
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have cp : 0 < c := div_pos hD (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (pow_pos hw r)) (sub_pos.mpr hξ))
  have kk : (k:ℝ)^(q+1) = (k:ℝ)^q*k := Real.rpow_add_one kp.ne' _
  rw [pairedWindowSaving,ps,ss]
  simp only [Nat.cast_mul,← mul_assoc (r.factorial:ℝ)]
  change ξ*((k:ℝ)*order)+((((k:ℝ)*c)⁻¹)^q*((k:ℝ)*L)^(q+1)/(q+1)-((k:ℝ)*L)*_) = _
  rw [_root_.mul_inv_rev,Real.mul_rpow (inv_nonneg.mpr cp.le) (inv_nonneg.mpr kp.le),
    Real.inv_rpow kp.le,Real.mul_rpow kp.le (Nat.cast_nonneg L),kk]
  field_simp [(Real.rpow_pos_of_pos kp q).ne']

end
end SquareFreeQuintic
