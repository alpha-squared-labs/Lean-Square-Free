/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreMovingChowLimit
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidenceLimitIdeal
public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreHilbertDegreeLimit
import Mathlib.Tactic

/-! A common subsequence for the ten weights, the Chow form, and the homogeneous ideal. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Filter OAI.QuarticPowerFree Fin.NatCast
open scoped Topology
noncomputable section

/-- On a single subsequence of the actual prime-side surfaces, the ten pivot
weights are fixed, every Hilbert cutoff stabilizes to that of the bounded
coefficient-limit ideal, and the nonzero Chow limit belongs to its incidence kernel. -/
theorem fibreCentreMovingHilbertIdeal (K : ℕ → Type) [∀ n,Field (K n)] [∀ n,Algebra ℂ (K n)]
    (D : ∀ n,Branch (K n)) (e : ℕ) (positive : 0<e) (surf : ∀ n,projectedDegree (D n).a 2 e) :
    ∃ (k : ℕ → ℕ) (ρ : Equiv.Perm (Fin 5)) (m : Fin 5 → Fin 2 → ℕ)
      (R : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e),
      let I := fun n => fibreCentreSurfaceIdeal (D (k n)).a
      let J := fibreCentreCoefficientIdeal I
      StrictMono k ∧ (∀ n i j,fibreBoundaryPivotWeight (D (k n)).a (ρ i)
        {a : Fin 4 | (ρ i).succAbove a≠ρ (i+((j.val+1:ℕ):Fin 5))} 1 (m i j)) ∧
      (∀ n,(R n).val.IsHomogeneous e ∧ fibreCentreLineIncidence (I n) (R n).val) ∧
      (∀ s,Tendsto (fun n => (R n).val.coeff s) atTop (𝓝 (Q.val.coeff s))) ∧
      Q.val.IsHomogeneous e ∧ (∃ v w : Fin 5 → ℂ,eval (fibreCentreMinors v w) Q.val≠0) ∧
      (∀ F∈J,∀ d,homogeneousComponent d F∈J) ∧
      (∀ b,∀ᶠ n in atTop,fibreCentreHilbert (I n) b=fibreCentreHilbert J b) ∧
      affineDimension J=3 ∧ affineDegree J=(e:ℚ) ∧ Q.val∈fibreCentreIncidenceIdeal J ∧
      ∀ (κ : Type) [Fintype κ] (Z : FibreCentreSurfaceCycle κ Q.val) (o : Fin 5 → ℂ), (∀ j,o j≠0) →
        (∀ a,0<Z.weight a) → (∀ a,affineDegree (Z.ideal a)=(Z.degree a:ℚ)) →
        (∃ mo,fibreCentreCycleMultiplicity Z o mo) ∧ ∀ mo,fibreCentreCycleMultiplicity Z o mo →
          mo≤e ∧ (e < ∑ j,∑ i,m i j → mo<e) := by
  obtain ⟨a,ρ,m,P,Q,ma,weights,forms,conv,deg,live,bound⟩ := fibreCentreActualMovingLimit K D e positive surf
  let I (n : ℕ) := fibreCentreSurfaceIdeal (D (a n)).a
  obtain ⟨b,mb,hom,dims⟩ := fibreCentreHilbertLimit I (fun n => fibreCentreSurfaceHomogeneous _)
  have limit (s) := (conv s).comp mb.tendsto_atTop
  have degrees (n : ℕ) := fibreCentreProjectedConeDegree (D (a (b n))).a (D (a (b n))).normalized.1 e positive (surf _)
  let _ : ∀ n, ((I ∘ b) n).IsPrime := fun _ => RingHom.ker_isPrime _
  have actual := fibreCentreHilbertDegreeLimit (I ∘ b) (fun n => fibreCentreSurfaceHomogeneous _) e positive
    (fun n => (degrees n).1) (fun n => (degrees n).2) _ dims
  refine ⟨a ∘ b,ρ,m,P ∘ b,Q,ma.comp mb,fun n => weights (b n),fun n => forms (b n),limit,
    deg,live,hom,dims,actual.1,actual.2,?_,bound⟩
  exact fibreCentreIncidenceKernelLimit (I ∘ b) (P ∘ b) Q limit (fun n =>
    fibreCentreFormInIncidenceIdeal (I (b n)) _ (forms (b n)).1 positive (forms (b n)).2)

end
end SquareFreeQuintic
