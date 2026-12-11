/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentrePrimitiveBracket
import Mathlib.Tactic

/-! A global equation for the actual line-incidence hypersurface of an integral surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

private theorem atFrame (v w : Fin 5 → ℂ) {P Q : Pl} (same : fibreCentreBracketMap P=fibreCentreBracketMap Q) :
    eval (fibreCentreMinors v w) P=eval (fibreCentreMinors v w) Q := by
  let z (ij : Fin 5 × Fin 2) : ℂ := ![v ij.1,w ij.1] ij.2
  exact (fibreCentreBracketAt z P).symm.trans ((congrArg (aeval z) same).trans (fibreCentreBracketAt z Q))

/-- Given the irreducible affine chart equation, its primitive homogeneous
lift generates the global incidence prime modulo the Grassmannian relations
and cuts out all incident lines, including those in the pivot boundary. -/
theorem fibreCentreGlobalFromChart {K : Type} [Field K] [Algebra ℂ K]
    (t : K) (u : Fin 3 → K) (q : A₆) (irr : Irreducible q)
    (gen : ∀ Q, aeval (fibreCentreAffineLineParameters t u) Q=0 ↔ q ∣ Q) :
    let I := fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ fibreCentreAffinePluckerMap H=q ∧
      H∉fibreCentrePivotBoundary ∧ fibreCentreLineIncidence I H ∧
      ∀ (P : Pl), P∈fibreCentreIncidenceIdeal I ↔
        ∃ B : Pl, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
  intro I
  obtain ⟨H,h,hom,lift,prim⟩ := fibreCentrePrimitiveChartLift q irr.ne_zero
  let J := fibreCentreIncidenceIdeal I
  have equiv (P : Pl) (d : ℕ) (hd : P.IsHomogeneous d) : P∈J ↔ q ∣ fibreCentreAffinePluckerMap P :=
    (fibreCentreChartDetectsIncidence t u P hd).trans (gen _)
  have mem : H∈J := (equiv H h hom).mpr (lift ▸ dvd_rfl)
  have divides (P : Pl) (d : ℕ) (hd : P.IsHomogeneous d) (member : P∈J) :
      ∃ B : Pl, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
    have div := (equiv P d hd).mp member
    rw [←lift,fibreCentreBracketSaturation H P h d hom hd] at div
    obtain ⟨k,B,fac⟩ := div
    exact fibreCentreCancelPivotPowers H prim P k B fac
  have allDegrees (P : Pl) (member : P∈J) :
      ∃ B : Pl, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
    choose B hB using fun d => divides _ d (homogeneousComponent_isHomogeneous d P)
      (fibreCentreIncidenceIdealHomogeneous I P member d)
    refine ⟨∑ d∈Finset.range (P.totalDegree+1),B d,?_⟩
    conv_lhs => rw [←sum_homogeneousComponent P,map_sum]
    simp only [Finset.mul_sum,map_sum,hB]
  refine ⟨H,h,hom,lift,prim,?_,?_⟩
  · intro v w frame
    change eval (fibreCentreMinors v w) H=0 ↔ _
    rw [←fibreCentreSurfaceIncidencePrimeLocus (fibreCentrePointFrame t u) v w frame]
    constructor
    · intro zero P hP
      obtain ⟨B,eqn⟩ := allDegrees P hP
      change eval (fibreCentreMinors v w) P=0
      rw [atFrame v w eqn,map_mul,zero,zero_mul]
    · exact fun vanish => vanish H mem
  · intro P
    refine ⟨allDegrees P,?_⟩
    rintro ⟨B,eqn⟩
    apply (fibreCentreIncidenceIdealIff I P).mpr
    intro v hv w
    rw [atFrame v w eqn,map_mul,(fibreCentreIncidenceIdealIff I H).mp mem _ hv w,zero_mul]

/-- A normalized integral surface with a transcendence basis of two
coordinate functions has a single reduced global incidence equation. -/
theorem fibreCentreGlobalHypersurface {K : Type} [Field K] [Algebra ℂ K]
    (rank : Algebra.trdeg ℂ K=2) (t : K) (u : Fin 3 → K) (ind : AlgebraicIndependent ℂ (u ∘ Fin.castSucc)) :
    let I := fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ Irreducible (fibreCentreAffinePluckerMap H) ∧
      H∉fibreCentrePivotBoundary ∧ fibreCentreLineIncidence I H ∧
      ∀ P, P∈fibreCentreIncidenceIdeal I ↔ ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
  obtain ⟨q,irr,_,gen⟩ := fibreCentreAffineLinePrincipal rank t u ind
  obtain ⟨H,h,hom,lift,prim,inc,principal⟩ := fibreCentreGlobalFromChart t u q irr gen
  exact ⟨H,h,hom,lift ▸ irr,prim,inc,principal⟩

end
end SquareFreeQuintic
