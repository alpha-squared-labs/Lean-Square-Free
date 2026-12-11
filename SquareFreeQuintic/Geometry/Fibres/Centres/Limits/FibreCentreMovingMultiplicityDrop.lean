/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreProjectiveCone

/-! The strict centre bound on a single sequence of moving direction branches. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter Fin.NatCast
open scoped Topology
noncomputable section

/-- On a prescribed nonzero coefficientwise limit, the strict centre
bound holds for every persistent cyclic weight profile of the source
surfaces. The chosen limit and its component decomposition are fixed. -/
theorem fibreCentreLimitMultiplicityDrop {κ : Type} [Fintype κ]
    (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)] (x : ∀ n,Fin 5 → K n)
    (unit : ∀ n j,x n j≠0) (e : ℕ) (surf : ∀ n,projectedDegree (x n) 2 e)
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (deg : ∀ n,(P n).val.IsHomogeneous e) (inc : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (x n)) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (degree : Q.val.IsHomogeneous e) (live : ∃ v w : Fin 5 → ℂ,
      eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0)
    (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
    (pivot : ∀ i j, 0 < m i j → ∀ᶠ n in atTop,fibreBoundaryPivotWeight (x n) (ρ i)
      {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j))
    (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ) (ou : ∀ j,o j≠0)
    (mo : ℕ) (centre : fibreCentreCycleMultiplicity Z o mo) :
    mo≤e ∧ (e < ∑ j,∑ i,m i j → mo<e) := by
  have total := fibreCentreCycleProductDegree Q.val e degree Z live
  apply fibreCentreCycleJetBound Z o ou mo e _ total centre
  intro cone
  rw [←total]
  exact fibreCentreCyclicLineBudget K x unit (fun _ => e) surf e P Q deg inc conv Z o ou cone ρ m pivot

/-- From actual homogeneous incidence forms on a sequence of direction
surfaces of fixed degree, choose a convergent subsequence preserving all
ten pivot weights. For every effective component decomposition of the
nonzero limit and its centre multiplicity, a heavy sum of line weights
forces the centre multiplicity to be at most the degree minus one. -/
theorem fibreCentreMovingMultiplicityDrop (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (surf : ∀ n,projectedDegree (D n).a 2 e)
    (P : ℕ → MvPolynomial FibreCentrePluckerIndex ℂ) (deg : ∀ n,(P n).IsHomogeneous e)
    (source : ∀ n,fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D n).a) (P n)) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (fibreCentreSurfaceIdeal (D (k n)).a) (R n).val) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧
      (∃ v w : Fin 5 → ℂ,eval (fun s : FibreCentrePluckerIndex => v s.val.1*w s.val.2-w s.val.1*v s.val.2) Q.val≠0) ∧
      ∀ (κ : Type) [Fintype κ] (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ), (∀ j,o j≠0) →
        ∀ mo,fibreCentreCycleMultiplicity Z o mo → mo≤e ∧ (e < ∑ j,∑ i,m i j → mo<e) := by
  obtain ⟨k,ρ,m,R,Q,incr,piv,inc,conv,hom,live,budget⟩ := fibreCentreMovingChowBudget K D e surf P deg source
  refine ⟨k,ρ,m,R,Q,incr,piv,inc,conv,hom,live,?_⟩
  intro κ _ Z o ou mo centre
  exact fibreCentreCycleJetBound Z o ou mo e _ (fibreCentreCycleProductDegree Q.val e hom Z live)
    centre (budget κ Z o ou)

end
end SquareFreeQuintic
