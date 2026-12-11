/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreBracketChart

/-! Saturating a homogeneous lift by the chart pivot in the Grassmannian ring. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ
local notation "A₆" => MvPolynomial (Fin 6) ℂ

/-- Chart divisibility is exactly divisibility of brackets after multiplication
by some power of the pivot. The witness belongs to the bracket algebra. -/
theorem fibreCentreBracketSaturation (H P : Pl) (h d : ℕ) (homH : H.IsHomogeneous h)
    (homP : P.IsHomogeneous d) :
    fibreCentreAffinePluckerMap H ∣ fibreCentreAffinePluckerMap P ↔
      ∃ (k : ℕ) (B : Pl), fibreCentreBracketMap (fibreCentrePivot^k*P)=fibreCentreBracketMap (H*B) := by
  constructor
  · rintro ⟨r,fac⟩
    obtain ⟨R,homR,lift⟩ := fibreCentreHomogeneousChartLift r
    let k := h+r.totalDegree
    refine ⟨k,fibreCentrePivot^d*R,?_⟩
    have left : (fibreCentrePivot^k*P).IsHomogeneous (k+d) := (isHomogeneous_X_pow _ _).mul homP
    have right : (H*(fibreCentrePivot^d*R)).IsHomogeneous (k+d) := by
      simpa only [fibreCentrePivot,k,add_assoc,add_left_comm,add_comm] using homH.mul ((isHomogeneous_X_pow _ d).mul homR)
    apply (fibreCentreChartFaithful _ _ _ left right).mp
    simpa only [map_mul,map_pow,fibreCentreChartPivot,one_pow,one_mul,lift] using fac
  · rintro ⟨k,B,eqn⟩
    exact ⟨fibreCentreAffinePluckerMap B,by
      simpa only [map_mul,map_pow,fibreCentreChartPivot,one_pow,one_mul] using fibreCentreChartOfBracketEq eqn⟩

/-- The actual homogeneous incidence ideal of an integral surface in adapted
coordinates is the pivot saturation of one homogeneous bracket equation. -/
theorem fibreCentreSurfaceBracketSaturation {K : Type} [Field K] [Algebra ℂ K]
    (rank : Algebra.trdeg ℂ K=2) (t : K) (u : Fin 3 → K) (ind : AlgebraicIndependent ℂ (u ∘ Fin.castSucc)) :
    let I := fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal (fibreCentrePointFrame t u))
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ Irreducible (fibreCentreAffinePluckerMap H) ∧
      fibreCentreBracketMap H≠0 ∧ ∀ (P : Pl) (d : ℕ), P.IsHomogeneous d →
      (P∈I ↔ ∃ (k : ℕ) (B : Pl), fibreCentreBracketMap (fibreCentrePivot^k*P)=fibreCentreBracketMap (H*B)) := by
  intro I
  obtain ⟨q,irr,_,gen⟩ := fibreCentreChartDivisibility rank t u ind
  obtain ⟨H,hom,lift⟩ := fibreCentreHomogeneousChartLift q
  refine ⟨H,_,hom,lift ▸ irr,?_,fun P d hp => ?_⟩
  · intro zero
    have eqn : fibreCentreBracketMap H=fibreCentreBracketMap 0 := zero.trans (map_zero _).symm
    exact irr.ne_zero (lift.symm.trans ((fibreCentreChartOfBracketEq eqn).trans (map_zero _)))
  · rw [gen P d hp,←lift,fibreCentreBracketSaturation H P _ d hom hp]

end
end SquareFreeQuintic
