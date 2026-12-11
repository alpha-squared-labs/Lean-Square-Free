/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreChow
import Mathlib.Tactic

/-! Restricting the Chow form in line Plücker coordinates to a fixed plane. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Finset
open scoped Topology
noncomputable section

/-- The ten Plücker coordinates of a line in five homogeneous coordinates. -/
abbrev FibreCentrePluckerIndex := {p : Fin 5 × Fin 5 // p.1<p.2}

/-- Minor of two spanning vectors in the chosen ambient coordinate columns. -/
def fibreCentrePlaneMinor (b : Fin 3 → Fin 5 → ℂ) (i j : Fin 3) (s : FibreCentrePluckerIndex) : ℂ :=
  b i s.val.1 * b j s.val.2 - b j s.val.1 * b i s.val.2

/-- For a plane with three spanning vectors, its lines have Plücker
coordinates linear in the three coefficients of their dual line equations. -/
def fibreCentreLineRestriction (b : Fin 3 → Fin 5 → ℂ) (s : FibreCentrePluckerIndex) :
    MvPolynomial (Fin 3) ℂ :=
  fibreCentrePlaneMinor b 1 2 s • X 0 + (-fibreCentrePlaneMinor b 0 2 s) • X 1 + fibreCentrePlaneMinor b 0 1 s • X 2

/-- Evaluating the restriction at the cross product of two plane points
gives the actual ambient two-by-two minor of their images. -/
theorem fibreCentreLineMinor (b : Fin 3 → Fin 5 → ℂ) (u v : Fin 3 → ℂ) (s : FibreCentrePluckerIndex) :
    let cross := ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]
    let point (z : Fin 3 → ℂ) (i : Fin 5) := ∑ j, z j*b j i
    aeval cross (fibreCentreLineRestriction b s) =
      point u s.val.1 * point v s.val.2 - point v s.val.1 * point u s.val.2 := by
  simp [fibreCentreLineRestriction,fibreCentrePlaneMinor,Fin.sum_univ_succ]
  ring

private theorem restrictionBound (b : Fin 3 → Fin 5 → ℂ) (s : FibreCentrePluckerIndex) :
    (fibreCentreLineRestriction b s).totalDegree ≤ 1 := by
  unfold fibreCentreLineRestriction
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le <;> exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
  · exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le

/-- Coefficientwise convergence in bounded degree commutes with restricting
to the lines in a fixed plane. -/
theorem fibreCentreRestrictLimit (d : ℕ) (b : Fin 3 → Fin 5 → ℂ)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) :
    ∀ a,Tendsto (fun n => (aeval (fibreCentreLineRestriction b) (P n).val).coeff a) atTop
      (𝓝 ((aeval (fibreCentreLineRestriction b) Q.val).coeff a)) := by
  classical
  let V := restrictTotalDegree FibreCentrePluckerIndex ℂ d
  let E := (basisRestrictTotalDegree FibreCentrePluckerIndex ℂ d).equivFun
  have coords : Tendsto (fun n => E (P n)) atTop (𝓝 (E Q)) := by
    apply tendsto_pi_nhds.mpr
    intro t
    simpa only [E, Module.Basis.equivFun_apply, basisRestrictTotalDegree_repr_apply] using conv t.val
  intro a
  let L := (lcoeff ℂ a).comp (((aeval (R := ℂ) (fibreCentreLineRestriction b)).toLinearMap.comp V.subtype).comp E.symm.toLinearMap)
  have lim := (L.continuous_of_finiteDimensional.tendsto (E Q)).comp coords
  simpa [L, Function.comp_def] using lim

/-- A fixed point factor on the proper slices of a convergent surface
sequence gives the lower bound on its coefficient in the limit slice.
The convergence hypothesis is on the original surface Chow forms. -/
theorem fibreCentreRestrictionWeight (d m : ℕ) (b : Fin 3 → Fin 5 → ℂ) (x : Fin 2 → ℂ)
    (w : (Fin 2 → ℂ) →₀ ℕ) (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (fixed : ∀ᶠ n in atTop, fibreCentrePointForm x ^ m ∣ aeval (fibreCentreLineRestriction b) (P n).val)
    (c : ℂ) (hc : c≠0) (cycle : aeval (fibreCentreLineRestriction b) Q.val =
      C c * ∏ y∈w.support, fibreCentrePointForm y ^ w y) : m≤w x := by
  let restrict (p : restrictTotalDegree FibreCentrePluckerIndex ℂ d) : restrictTotalDegree (Fin 3) ℂ d :=
    ⟨_, aeval_mem_restrictTotalDegree p.val (fun s _ => restrictionBound b s) p.property⟩
  exact fibreCentreSliceWeight d m x w (fun n => restrict (P n)) (restrict Q)
    (fibreCentreRestrictLimit d b P Q conv) fixed c hc cycle

end
end SquareFreeQuintic
