/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreSurfaceChowDegree
public import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreEffectiveCycle
import Mathlib.Tactic

/-! Fixed-degree incidence forms and the moving strict-centre
reduction for the actual prime-factor blocks. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree Fin.NatCast
open scoped Topology
noncomputable section

/-- Choose the forms from the actual moving surfaces, then choose one
subsequence preserving the ten line weights and having a nonzero Chow
limit. A positive cycle decomposition of the limit with its true
component degrees supplies the strict centre bound. -/
theorem fibreCentreActualMovingLimit (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (positive : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D (k n)).a) (R n).val) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧
      (∃ v w : Fin 5 → ℂ,eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0) ∧
      ∀ (κ : Type) [Fintype κ] (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ), (∀ j,o j≠0) →
        (∀ a,0<Z.weight a) → (∀ a,affineDegree (Z.ideal a)=(Z.degree a:ℚ)) →
        (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧ ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e < ∑ j,∑ i,m i j → mo<e) := by
  choose P hom nz incidence principal using fun n =>
    fibreCentreProjectedChowForm (D n).a (D n).normalized.1 e positive (surf n)
  obtain ⟨k,ρ,m,R,Q,incr,pivot,forms,conv,degree,live,bound⟩ :=
    fibreCentreMovingMultiplicityDrop K D e surf P hom incidence
  refine ⟨k,ρ,m,R,Q,incr,pivot,forms,conv,degree,live,?_⟩
  intro κ _ Z o ou positiveWeight trueDegree
  exact ⟨fibreCentreEffectiveMultiplicity Z positiveWeight trueDegree o,bound κ Z o ou⟩

end
end SquareFreeQuintic
