/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreAffineIncidence
public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreChartDegree
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! The affine line equation for the generic point in a live chart of a projective surface. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₄" => MvPolynomial (Fin 4) ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ

/-- On any integral surface in affine four-space the pivot for the line
parameter can be chosen from the four ambient coordinates. The resulting
six-parameter incidence kernel has an irreducible generator. -/
theorem fibreCentreAffineSurfaceEquation (I : Ideal A₄) [I.IsPrime] (dim : affineDimension I=2) :
    ∃ (σ : Equiv.Perm (Fin 4)) (P : MvPolynomial (Fin 6) ℂ),
      Irreducible P ∧ P.degreeOf 0≠0 ∧ ∀ Q,
        aeval (fibreCentreAffineLineParameters (genericPoint I (σ 3))
          (fun j => genericPoint I (σ j.castSucc))) Q=0 ↔ P ∣ Q := by
  let A := A₄ ⧸ I
  let L := FractionRing A
  have rank : Algebra.trdeg ℂ A=2 := by
    rw [←hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)]
    exact_mod_cast dim
  have rankL : Algebra.trdeg ℂ L=2 := by
    have alg : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
    rw [←trdeg_add_eq ℂ A (A := L),trdeg_eq_zero_iff.mpr alg,add_zero,rank]
  obtain ⟨m,j,ind,card⟩ := coordinate_transcendence_basis I
  have size : m=2 := by exact_mod_cast card.symm.trans rank
  subst m
  let inc (a : Fin 2) : Fin 4 := a.castSucc.castSucc
  have injective : Function.Injective inc := Fin.castSucc_injective 3 |>.comp (Fin.castSucc_injective 2)
  have ji : Function.Injective j := fun a b h => ind.injective (congrArg (fun k => Ideal.Quotient.mk I (X k)) h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair inc j injective ji
  let u (k : Fin 3) := genericPoint I (σ k.castSucc)
  have independent : AlgebraicIndependent ℂ (u ∘ Fin.castSucc) := by
    have eqn : u ∘ Fin.castSucc = fun a => genericPoint I (j a) :=
      funext fun a => congrArg (genericPoint I) (hσ a)
    rw [eqn]
    exact ind.map' (f := IsScalarTower.toAlgHom ℂ A L) (IsFractionRing.injective A L)
  exact ⟨σ,fibreCentreAffineLinePrincipal rankL (genericPoint I (σ 3)) u independent⟩

/-- Applying the affine kernel construction on an arbitrary live pivot
chart of an integral homogeneous surface cone requires only its Hilbert
dimension. The origin for the chart translation has all coordinates zero. -/
theorem fibreCentreConeChartEquation (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I, ∀ d, homogeneousComponent d F∈I) (i : Fin 5) (live : genericPoint I i≠0) :
    let J := fibreCentreCentredIdeal I 0 i
    letI : J.IsPrime := RingHom.ker_isPrime _
    ∃ (σ : Equiv.Perm (Fin 4)) (P : MvPolynomial (Fin 6) ℂ),
      Irreducible P ∧ P.degreeOf 0≠0 ∧ ∀ Q,
        aeval (fibreCentreAffineLineParameters (genericPoint J (σ 3))
          (fun j => genericPoint J (σ j.castSucc))) Q=0 ↔ P ∣ Q := by
  intro J
  let _ : J.IsPrime := RingHom.ker_isPrime _
  exact fibreCentreAffineSurfaceEquation J (fibreCentreCentredDegree I dim hom 0 i live).1

end
end SquareFreeQuintic
