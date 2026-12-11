/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.FibreRayHilbert
public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorBudget
public import SquareFreeQuintic.Counting.Windows.Budgets.ProjectedBlockBudget
public import SquareFreeQuintic.Determinant.Columns.BranchFilteredSections
import all SquareFreeQuintic.Determinant.Columns.MovingHilbert

/-! The projected-base budget and a common finite choice of section columns. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial
open scoped Classical Topology
noncomputable section
universe u

/-- When the integral ray degree is fixed, supplies a column length before
the branch is chosen. Every branch of that degree supplies independent
columns of exactly that length from the same finite family of sections. -/
theorem fibreRayColumns (r : ℕ) (hr : 0 < r) (a b e : ℕ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h ρ v : ℝ) (hv : 0 < v) (mo : ℕ)
    (strict : mo = 0 ∨ (1+1/(r:ℝ))*h/((e:ℝ)/(a:ℝ)^r)^(1/(r:ℝ))-(v/(mo:ℝ))^(1/(r:ℝ)) < ρ) :
    let N := Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ, ∀ᶠ n : ℕ in atTop, let A := a*n; let B := b*n
      let L := projectedBlockLength N r e n
      0 < n ∧ 0 < L ∧
      (L:ℝ)*(A:ℝ)*h-fibreTaylorSaving r L mo ε v W < ρ*monomialWeight r L ∧
      ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
        Algebra.trdeg ℂ K = r → MixedDegrees D r d → mixedIntegralVolume r d a b = e →
        ∃ rows : Fin L → FilteredSectionIndex 5 A B, (∀ i, rows i ∈ filteredSectionMenu 5 A B) ∧
          LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b)
            ((pairedBoundarySection D.θ 0 1)^(rows i).1.val*filteredSectionMonomial (rows i))) := by
  intro N
  let H (n : ℕ) := projectedBlockLength N r e n
  let A (n : ℕ) := (a:ℝ)*(n:ℝ)
  let V := (e:ℝ)/(a:ℝ)^r
  have vp : 0 < V := by dsimp [V]; positivity
  have large : Tendsto A atTop atTop := Tendsto.const_mul_atTop (Nat.cast_pos.mpr ha) tendsto_natCast_atTop_atTop
  have asympt := ((normalizedChoose r (N*e)).const_mul (e:ℝ)).div_const ((a:ℝ)^r)
  have volume : Tendsto (fun n => (r.factorial:ℝ)*(H n:ℝ)/(A n)^r) atTop (𝓝 V) := by
    rw [show V = ((e:ℝ)*1)/(a:ℝ)^r by rw [mul_one]]
    apply asympt.congr'
    filter_upwards with n
    simp only [H,projectedBlockLength,A,Nat.cast_mul,mul_pow,div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨ε,ep,budget⟩ := fibreFiniteTaylorBudget r hr V h ρ v mo vp hv A H large volume strict
  refine ⟨ε,ep,fun W => ?_⟩
  filter_upwards [budget W,eventually_ge_atTop (N*e),eventually_gt_atTop (0:ℕ)] with n margin room np
  intro a' b' L
  have lp : 0 < L := Nat.mul_pos he (Nat.choose_pos (Nat.le_add_left ..))
  refine ⟨np,lp,by simpa only [a',L,H,A,Nat.cast_mul] using margin,?_⟩
  intro K _ _ D d dim mixed vol
  have bound : L ≤ biHilbert D.a D.b a' b' := by
    have h := branchRayHilbertLower D dim d mixed a b ha hb n
      (show N*mixedIntegralVolume r d a b ≤ n by rwa [vol])
    simpa only [vol,L,H,projectedBlockLength] using h
  let idx := Function.Embedding.refl (Fin 5)
  obtain ⟨S,menu,ind,_,card,_,_,_⟩ := branchFilteredSectionBasis D idx 0 1 (by decide) a' b'
  change S.card = biHilbert D.a D.b a' b' at card
  let chooseRows := (Fin.castLEEmb (bound.trans_eq card.symm)).trans
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.toEmbedding
  refine ⟨fun i => (chooseRows i).val,fun i => menu (chooseRows i).property,?_⟩
  have independent : LinearIndependent ℂ (fun j : S => aeval (Sum.elim D.a D.b)
      ((pairedBoundarySection D.θ 0 1)^j.val.1.val*filteredSectionMonomial j.val)) := ind
  exact independent.comp chooseRows chooseRows.injective


/-- The dimension-three specialization used for surface bases. -/
theorem fibreSurfaceRayColumns (a b e : ℕ) (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h ρ w : ℝ) (hw : 0 < w) (mo : ℕ)
    (strict : mo = 0 ∨ (1+1/(3:ℝ))*h/((e:ℝ)/(a:ℝ)^3)^(1/3:ℝ)-(w^2/(mo:ℝ))^(1/3:ℝ) < ρ) :
    let N := Fintype.card ((Fin a → Fin 5) × (Fin b → Fin 5))
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ, let c := ((mo:ℝ)+ε)/(6*w^2)
      ∀ᶠ n : ℕ in atTop, let A := a*n; let B := b*n
      let L := projectedBlockLength N 3 e n
      0 < n ∧ 0 < L ∧
      (L:ℝ)*(A:ℝ)*h-((c⁻¹)^(1/3:ℝ)*(L:ℝ)^((1/3:ℝ)+1)/((1/3:ℝ)+1)-(L:ℝ)*(W+2)) < ρ*monomialWeight 3 L ∧
      ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K) (d : ℕ → ℕ),
        Algebra.trdeg ℂ K = 3 → MixedDegrees D 3 d → mixedIntegralVolume 3 d a b = e →
        ∃ rows : Fin L → FilteredSectionIndex 5 A B, (∀ i, rows i ∈ filteredSectionMenu 5 A B) ∧
          LinearIndependent ℂ (fun i => aeval (Sum.elim D.a D.b)
            ((pairedBoundarySection D.θ 0 1)^(rows i).1.val*filteredSectionMonomial (rows i))) := by
  simpa only [fibreTaylorSaving, show (3:ℕ).factorial = 6 from rfl, Nat.cast_ofNat] using
    fibreRayColumns 3 (by decide) a b e ha hb he h ρ (w^2) (pow_pos hw _) mo strict

end
end SquareFreeQuintic
