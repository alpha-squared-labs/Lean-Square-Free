/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Determinant.Fibres.Taylor.FibreTaylorRelations
public import SquareFreeQuintic.Geometry.Fibres.Centres.Jets.FibreCentreMovingJets
import all SquareFreeQuintic.Determinant.Taylor.Jets.WeightedJet
import TauCeti.LinearAlgebra.Matrix.Rank

/-! Transport the full relation jet basis to the moving direction and time charts. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Filter Matrix MvPolynomial
open scoped Topology Classical
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "A" => MvPolynomial (Option (Fin 4)) ℂ

private theorem eventual_inverse_minor {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : ℕ → Matrix α β ℂ) (L : Matrix α β ℂ) (ind : LinearIndependent ℂ L.row)
    (lim : ∀ a b, Tendsto (fun n => F n a b) atTop (𝓝 (L a b))) :
    ∃ (pick : α ↪ β) (C : ℝ), 0 < C ∧ ∀ᶠ n in atTop,
      let M := (F n).submatrix id pick
      M*M⁻¹ = 1 ∧ ∀ a b, ‖M⁻¹ a b‖ ≤ C := by
  obtain ⟨pick,live⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp ind
  let R := L.submatrix id pick
  obtain ⟨C,Cpos,near⟩ := local_minor_inverse id R continuousAt_id live
  have entry : Tendsto (fun n => (F n).submatrix id pick) atTop (𝓝 R) :=
    tendsto_pi_nhds.mpr (fun a => tendsto_pi_nhds.mpr (fun b => lim a (pick b)))
  exact ⟨pick,C,Cpos,(entry.eventually near).mono (fun _ h => h.2)⟩

/-- The time coordinate and the four centred ratios in the selected direction chart. -/
def fibreTaylorVariables (o x : Fin 5 → ℂ) (i : Fin 5) (t : ℂ) : Option (Fin 4) → ℂ :=
  Option.elim' t (fun j => x (i.succAbove j)/x i-o (i.succAbove j)/o i)

/-- The limiting weighted relation rows lift to bounded-degree equations
of the moving base, with one minor invertible with bounded inverse along
the tail. The equations vanish at the actual normalized samples with any
value of the time coordinate. -/
theorem fibreTaylorMovingMinor (I : ℕ → Ideal A₅) (o : ℕ → Fin 5 → ℂ) (c : Fin 5 → ℂ) (i : Fin 5)
    (lim : ∀ j, Tendsto (fun n => o n j) atTop (𝓝 (c j))) (live : c i ≠ 0)
    (hom : ∀ n F, F ∈ I n → ∀ d, homogeneousComponent d F ∈ I n) (w Z : ℝ) (hw : 0 < w) :
    let T := jetExponents (Option.elim' 1 (fun _ : Fin 4 => w)) Z
    let H := fibreCentreSchemeJetRank (fibreCentreCoefficientIdeal I) c i
    ∃ (r : ℕ) (F : Fin r → A) (G : ℕ → Fin r → A) (D : ℕ) (pick : Fin r ↪ T) (C : ℝ),
      r+fibreTaylorRank H w Z = T.card ∧ (∀ n a, (G n a).totalDegree ≤ D) ∧
      (∀ a m, Tendsto (fun n => (G n a).coeff m) atTop (𝓝 ((F a).coeff m))) ∧
      (∀ n a t (x : Fin 5 → ℂ), x i ≠ 0 → (∀ P ∈ I n, eval x P = 0) →
        eval (fibreTaylorVariables (o n) x i t) (G n a) = 0) ∧
      0 < C ∧ ∀ᶠ n in atTop,
        let M := (Matrix.of fun a (m : T) => (G n a).coeff m.val).submatrix id pick
        M*M⁻¹ = 1 ∧ ∀ a b, ‖M⁻¹ a b‖ ≤ C := by
  classical
  intro T H
  let J := fibreCentreSchemeChartIdeal (fibreCentreCoefficientIdeal I) c i
  obtain ⟨r,P,hp,ind,size⟩ := fibreTaylorRelationRows J w Z hw
  have rankSum : r+fibreTaylorRank H w Z = T.card := size
  have lift (a : Fin r) (j : Fin ⌈Z⌉₊) := fibreCentreMovingChartEquation I o c i lim live (hp a j)
  choose d Q inside convergence using lift
  let F (a : Fin r) := fibreTaylorTimePolynomial (P a)
  let G (n : ℕ) (a : Fin r) := fibreTaylorTimePolynomial (fun j => Q a j n)
  let D := ⌈Z⌉₊+∑ a,∑ j, d a j
  have degree (n : ℕ) (a : Fin r) : (G n a).totalDegree ≤ D := by
    apply totalDegree_finsetSum_le
    intro j _
    have degrees : d a j ≤ ∑ b,∑ k, d b k :=
      (single_le_sum (fun k _ => Nat.zero_le (d a k)) (mem_univ j)).trans
        (single_le_sum (fun b _ => Nat.zero_le (∑ k, d b k)) (mem_univ a))
    have power : ((X none : A)^j.val).totalDegree ≤ j.val := (totalDegree_X_pow none j.val).le
    exact (totalDegree_mul ..).trans (Nat.add_le_add (power.trans j.isLt.le)
      (((totalDegree_rename_le ..).trans (inside a j n).2).trans degrees))
  have coeff (a : Fin r) (m : Option (Fin 4) →₀ ℕ) :
      Tendsto (fun n => (G n a).coeff m) atTop (𝓝 ((F a).coeff m)) := by
    simp only [G,F,fibreTaylorTimePolynomialCoeff]
    split_ifs with tm
    · exact convergence a ⟨m none,tm⟩ m.some
    · exact tendsto_const_nhds
  have vanish (n : ℕ) (a : Fin r) (t : ℂ) (x : Fin 5 → ℂ) (hx : x i ≠ 0)
      (point : ∀ P ∈ I n, eval x P = 0) :
      eval (fibreTaylorVariables (o n) x i t) (G n a) = 0 := by
    simp only [G,fibreTaylorTimePolynomial,map_sum]
    apply sum_eq_zero
    intro j _
    rw [map_mul,eval_rename]
    have zero := fibreCentreChartEquationAt (hom n) (o n) x i hx point (Q a j n) (inside a j n).1
    exact mul_eq_zero_of_right _ zero
  let L : Matrix (Fin r) T ℂ := Matrix.of fun a m => (F a).coeff m.val
  let R (n : ℕ) : Matrix (Fin r) T ℂ := Matrix.of fun a m => (G n a).coeff m.val
  obtain ⟨pick,C,Cpos,minor⟩ := eventual_inverse_minor R L ind (fun a m => coeff a m.val)
  exact ⟨r,F,G,D,pick,C,rankSum,degree,coeff,vanish,Cpos,minor⟩

end
end SquareFreeQuintic
