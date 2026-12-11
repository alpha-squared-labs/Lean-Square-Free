/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreCycleBudget
public import SquareFreeQuintic.Counting.Windows.Fibres.FibreBoundaryWindowVolumes
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Cycles.FibreBoundarySupportWeights
import Mathlib.Tactic

/-! The actual ten direction-branch multiplicities in the limit cycle argument. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Fin.NatCast MvPolynomial Filter
open scoped Topology
noncomputable section

/-- Sum of the ten actual pivot weights in the cyclic labelling of a branch. -/
theorem fibreCentreCyclicLineBudget {κ : Type} [Fintype κ]
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)] (x : ∀ n,Fin 5 → K n)
    (unit : ∀ n j,x n j≠0) (degrees : ℕ → ℕ) (surf : ∀ n,projectedDegree (x n) 2 (degrees n))
    (q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (deg : ∀ n,(P n).val.IsHomogeneous (degrees n)) (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : ∀ a (z : Fin 5 → ℂ),(∀ F∈Z.ideal a,aeval z F=0) →
      ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0)
    (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
    (pivot : ∀ i j, 0 < m i j → ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) (ρ i)
      {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) :
    ∑ j,∑ i,m i j ≤ ∑ a,Z.weight a*Z.degree a := by
  have diff : ∀ (i : Fin 5) (j : Fin 2),i≠i+((j.val+1:ℕ):Fin 5) := by decide
  let left (s : Fin 2 × Fin 5) := ρ s.2
  let right (s : Fin 2 × Fin 5) := ρ (s.2+((s.1.val+1:ℕ):Fin 5))
  choose k eqn using fun (s : Fin 2 × Fin 5) => Fin.exists_succAbove_eq (ρ.injective.ne (diff s.2 s.1)).symm
  have endpoints (s) : (left s).succAbove (k s)=right s := eqn s
  have axes : Function.Injective (fun s => ({left s,(left s).succAbove (k s)} : Finset (Fin 5))) := by
    simp_rw [endpoints]
    exact (pairList ρ).1
  have bound := fibreCentreCycleLineBudget K x unit degrees surf q P Q deg source conv Z o ou cone
    left k axes (fun s => m s.2 s.1) (fun s pos => by
      filter_upwards [pivot s.2 s.1 pos] with n hp
      change fibreBoundaryPivotWeight (x n) (left s) {a | (left s).succAbove a≠right s} 1 _ at hp
      have axesSet : {a | (left s).succAbove a≠right s} = {a | a≠k s} := by
        ext a
        change (left s).succAbove a≠right s ↔ a≠k s
        rw [←endpoints s]
        exact not_congr Fin.succAbove_right_inj
      rwa [axesSet] at hp)
  simpa only [Fintype.sum_prod_type] using bound

/-- A convergent sequence of surface incidence forms, its weighted cone
cycle in the maximal case and persistence of the original line weights
suffice for both window inequalities. The strict centre bound uses the
same ten line weights as the mixed volume formula. -/
theorem directionBranchFibreWindowOfCycle {L κ : Type} [Field L] [Algebra ℂ L] [Fintype κ]
    (D : Branch L) (e : ℕ) (d : ℕ → ℕ) (dim : Algebra.trdeg ℂ L=3)
    (mixed : MixedDegrees D 3 d) (surface : projectedDegree D.a 2 e) (he : 0<e)
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)] (x : ∀ n,Fin 5 → K n)
    (unit : ∀ n j,x n j≠0) (degrees : ℕ → ℕ) (surf : ∀ n,projectedDegree (x n) 2 (degrees n))
    (q : ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ q) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ q)
    (deg : ∀ n,(P n).val.IsHomogeneous (degrees n)) (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (Z : FibreCentreSurfaceCycle κ Q.val) (budget : ∑ a,Z.weight a*Z.degree a≤e)
    (mo : ℕ) (positive : 0 < mo) (centre : mo≤e) (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (cone : mo=e → ∀ a (z : Fin 5 → ℂ),(∀ F∈Z.ideal a,aeval z F=0) →
      ∀ t : ℂ,∀ F∈Z.ideal a,aeval (fun j => t*o j+z j) F=0)
    (persist : ∀ i j m,0 < m → fibreBoundaryPivotWeight D.a i {a : Fin 4 | i.succAbove a≠j} 1 m →
      ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) i {a : Fin 4 | i.succAbove a≠j} 1 m) :
    ∃ (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ),
      (∀ i j, fibreBoundaryPivotWeight D.a (ρ i) {k : Fin 4 | (ρ i).succAbove k≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (e < ∑ j,∑ i,m i j → mo<e) ∧
      ∀ α : ℝ, let M := ∑ j,∑ i,m i j
        let T (t : ℝ) := (4/3)*((α+(5-2*α)*t)/5)/(mixedVolume 3 d 1 t)^(1/3:ℝ) - (0.15605^2/mo)^(1/3:ℝ)
        T (1/2) < (if e=6 ∧ M=10 then 0.06725 else 0.0652) ∧ (e=6 → M=10 → 1.33≤α → T (3/5)<0.0652) := by
  classical
  obtain ⟨ρ,μ,m,_,pivot,_,threshold⟩ := directionBranchFibreWindow D e d dim mixed surface he
  have strict (heavy : e < ∑ j,∑ i,m i j) : mo<e := by
    apply centre.lt_of_ne
    intro maximal
    have charge := fibreCentreCyclicLineBudget K x unit degrees surf q P Q deg source conv Z o ou (cone maximal) ρ m
      (fun i j pos => persist _ _ _ pos (pivot i j))
    exact heavy.not_ge (charge.trans budget)
  refine ⟨ρ,m,pivot,strict,fun α => threshold mo α (by exact_mod_cast positive) (by exact_mod_cast centre) ?_⟩
  intro heavy
  have gap : (mo:ℝ)+1≤e := by exact_mod_cast strict heavy
  linarith

end
end SquareFreeQuintic
