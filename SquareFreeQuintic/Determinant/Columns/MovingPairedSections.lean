/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Columns.MovingHilbert
public import SquareFreeQuintic.Determinant.Columns.BranchFilteredSections

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter MvPolynomial
open scoped Topology
noncomputable section
universe u

/-- For a bounded list of bidegrees, the paired Hilbert
functions depend only on the bidegree at every index. One
starting scale works for all allowed branches, projections
and equations with the determinant parameters fixed. -/
theorem uniformPairedMultiplicityBudget (r bound a b k : ℕ) (hk : 0 < k) (overhead : ℝ) (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K)
      (idx : Fin (r+1) ↪ Fin 5) (l s : ℕ) (_ : l ≤ bound) (_ : s ≤ bound) (_ : 0 < l+s)
      (P : BiPoly (r+1)) (_ : sectionEquation D idx P l s),
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      jointThreshold r (V 1 t) h ξ (filtrationMean V t) w Dξ/(k:ℝ)^(1/(r:ℝ)) < ρ →
        hilbertMultiplicityBudget r k overhead h ξ w Dξ ρ (biHilbert (D.a ∘ idx) (D.b ∘ idx)) (m*a) (m*b) := by
  classical
  let S (l s : ℕ) : Set (ℕ → ℕ → ℕ) := {H | (∀ a b, (H a b:ℝ) =
    coneCutDifference (coneBoxCount r a b) (pairedCuts r l s) 0 0) ∧
    ∀ {a b a' b'}, a ≤ a' → b ≤ b' → H a b ≤ H a' b'}
  let strict (l s : ℕ) := jointThreshold r (pairedVolume r l s 1 ((b:ℝ)/a)) h ξ
    (filtrationMean (pairedVolume r l s) ((b:ℝ)/a)) w Dξ/(k:ℝ)^(1/(r:ℝ)) < ρ
  have each (l s : Fin (bound+1)) : ∀ᶠ m : ℕ in atTop, 0 < l.val+s.val → strict l s →
      ∀ H ∈ S l s, hilbertMultiplicityBudget r k overhead h ξ w Dξ ρ H (m*a) (m*b) := by
    by_cases active : 0 < l.val+s.val ∧ strict l s
    · obtain ⟨degree,margin⟩ := active
      have rays (H : ℕ → ℕ → ℕ → ℕ) (all : ∀ m, H m ∈ S l s) :
          MovingHilbertRays r (pairedVolume r l s) H := by
        intro i j hi hj k hk
        apply ((pairedDifferenceLimit r l s i j hr hi hj).comp hk).congr
        intro m
        simp only [Function.comp_apply,(all m).1,Nat.mul_comm i (k m),Nat.mul_comm j (k m)]
      have cont : Continuous (fun p : ℝ × ℝ => pairedVolume r l s p.1 p.2) := by
        rcases hr with rfl|rfl <;> dsimp [pairedVolume] <;> fun_prop
      have hom (c x y : ℝ) : pairedVolume r l s (c*x) (c*y) = c^r*pairedVolume r l s x y := by
        rcases hr with rfl|rfl <;> simp [pairedVolume] <;> ring
      have positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < pairedVolume r l s x y := by
        rcases Nat.eq_zero_or_pos l.val with h₁|h₁
        · have h₂ : 0 < (s.val:ℝ) := by exact_mod_cast (show 0 < s.val by omega)
          rcases hr with rfl|rfl <;> simp [pairedVolume,h₁] <;> positivity
        · have h₁' : 0 < (l.val:ℝ) := Nat.cast_pos.mpr h₁
          rcases hr with rfl|rfl <;> dsimp [pairedVolume] <;> positivity
      have est := uniformHilbertMultiplicityBudget k hk overhead (by omega : 0 < r) (S l s) (pairedVolume r l s) rays
        (fun _ h => h.2) cont hom positive a b ha hb h ξ w Dξ ρ hξ hw hD margin
      exact est.mono fun _ ok _ _ => ok
    · exact .of_forall fun _ d st => (active ⟨d,st⟩).elim
  filter_upwards [eventually_all.mpr fun l => eventually_all.mpr (each l)] with m good K _ _ D idx l s hl hs pos P eqn V t strictP
  apply good ⟨l,by omega⟩ ⟨s,by omega⟩ pos strictP
  exact ⟨pairedHilbertFunction D r l s hr idx P eqn,
    fun {_ _ _ _} h₁ h₂ => biHilbertMonoOfAxis _ _ 0 (D.unitCoords (idx 0)).1 (D.unitCoords (idx 0)).2 h₁ h₂⟩

/-- For a bounded list of bidegrees, the paired Hilbert
functions depend only on the bidegree at every index. One
starting scale works for all allowed branches, projections
and equations with the determinant parameters fixed. -/
theorem uniformPairedJetBudget (r bound a b : ℕ) (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K)
      (idx : Fin (r+1) ↪ Fin 5) (l s : ℕ) (_ : l ≤ bound) (_ : s ≤ bound) (_ : 0 < l+s)
      (P : BiPoly (r+1)) (_ : sectionEquation D idx P l s),
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      jointThreshold r (V 1 t) h ξ (filtrationMean V t) w Dξ < ρ →
        hilbertJetBudget r h ξ w Dξ ρ (biHilbert (D.a ∘ idx) (D.b ∘ idx)) (m*a) (m*b) := by
  have cut := uniformPairedMultiplicityBudget.{u} r bound a b 1 one_pos 0 hr ha hb h ξ w Dξ ρ hξ hw hD
  simpa only [Nat.cast_one,Real.one_rpow,div_one,hilbertMultiplicityBudget,hilbertJetBudget,one_mul,mul_zero,add_zero] using cut

/-- The common degree threshold for paired images can be used with
genuine adapted polynomial columns. Their count and total order realize
the finite determinant and good-prime inequality on the chosen image. -/
theorem uniformPairedSectionMargin (r bound a b : ℕ) (hr : r=2 ∨ r=3) (ha : 0 < a) (hb : 0 < b)
    (h ξ w Dξ ρ : ℝ) (hξ : ξ < 1) (hw : 0 < w) (hD : 0 < Dξ) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : Type u) [Field K] [Algebra ℂ K] (D : Branch K)
      (idx : Fin (r+1) ↪ Fin 5) (l s : ℕ) (_ : l ≤ bound) (_ : s ≤ bound) (_ : 0 < l+s)
      (P : BiPoly (r+1)) (_ : sectionEquation D idx P l s) (o j : Fin (r+1)) (_ : o ≠ j),
      let V := pairedVolume r l s
      let t := (b:ℝ)/a
      let A := m*a
      let B := m*b
      let L := pairedBoundarySection (D.θ ∘ idx) o j
      let F := fun e : FilteredSectionIndex (r+1) A B => L^e.1.val*filteredSectionMonomial e
      let v := fun e => aeval (Sum.elim (D.a ∘ idx) (D.b ∘ idx)) (F e)
      let q := 1/(r:ℝ)
      let c := Dξ/((r.factorial:ℝ)*w^r*(1-ξ))
      jointThreshold r (V 1 t) h ξ (filtrationMean V t) w Dξ < ρ →
        ∃ T ⊆ filteredSectionMenu (r+1) A B, LinearIndepOn ℂ v (T : Set _) ∧
          Submodule.span ℂ (v '' (T : Set _)) = Submodule.span ℂ (biMonomialValues (D.a ∘ idx) (D.b ∘ idx) A B) ∧
          (∀ e ∈ T, bidegree (F e) A B) ∧
          (T.card:ℝ)*A*h-ξ*(∑ e ∈ T, (e.1.val:ℝ)) -
            ((c⁻¹)^q*(T.card:ℝ)^(q+1)/(q+1)-(T.card:ℝ)*((r:ℝ)*w+(1-ξ)+2)) <
              ρ*(monomialWeight r T.card : ℝ) := by
  filter_upwards [uniformPairedJetBudget.{u} r bound a b hr ha hb h ξ w Dξ ρ hξ hw hD]
    with m cut K _ _ D idx l s hl hs pos P eqn o j diff V t A B L F v q c strict
  have good := cut K D idx l s hl hs pos P eqn strict
  obtain ⟨T,sub,ind,poly,card,sp,_,orders⟩ := branchFilteredSectionBasis D idx o j diff A B
  refine ⟨T,sub,ind,sp,poly,?_⟩
  rw [← Nat.cast_sum,orders,Nat.cast_sum,card]
  exact good

end
end SquareFreeQuintic
