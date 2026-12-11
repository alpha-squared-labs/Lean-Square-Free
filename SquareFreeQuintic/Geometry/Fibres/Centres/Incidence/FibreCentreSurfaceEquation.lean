/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreSurfaceChartModel
import all SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreEffectiveCycle
import Mathlib.Tactic

/-! The global reduced equation for an arbitrary integral surface in projective four-space. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial OAI.QuarticPowerFree
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private def reorder : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (![3,0,1,2] : Fin 4 → Fin 4) (by decide)

private def surfaceLabels (i : Fin 5) (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) :=
  (finSuccEquiv 4).trans (((reorder.trans σ).optionCongr).trans (finSuccEquiv' i).symm)

private theorem frameOrder {K : Type} [Field K] (i : Fin 5) (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → K) :
    (i.insertNth 1 y : Fin 5 → K) ∘ surfaceLabels i σ=fibreCentrePointFrame (y (σ 3)) (fun j => y (σ j.castSucc)) := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [surfaceLabels,fibreCentrePointFrame,Function.comp_def]
  · simp only [Function.comp_apply,surfaceLabels,Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,Option.map_some,
      finSuccEquiv'_symm_some,Fin.insertNth_apply_succAbove]
    fin_cases a <;> rfl

/-- For every homogeneous prime of cone dimension three in five coordinates,
one homogeneous equation cuts out precisely its incident projective lines.
It generates the full incidence prime modulo bracket identities. -/
theorem fibreCentreSurfaceEquationGlobal (I : Ideal A₅) [I.IsPrime] (dim : affineDimension I=3)
    (hom : ∀ F∈I, ∀ n, homogeneousComponent n F∈I) :
    ∃ (H : Pl) (h : ℕ), H.IsHomogeneous h ∧ fibreCentreBracketMap H≠0 ∧ fibreCentreLineIncidence I H ∧
      ∀ P, P∈fibreCentreIncidenceIdeal I ↔ ∃ B, fibreCentreBracketMap P=fibreCentreBracketMap (H*B) := by
  obtain ⟨i,live⟩ := liveCoordinate I dim
  let J := fibreCentreCentredIdeal I 0 i
  let _ : J.IsPrime := RingHom.ker_isPrime _
  let y : Fin 5 → FractionRing (MvPolynomial (Fin 4) ℂ ⧸ J) := i.insertNth 1 (genericPoint J)
  have recovers : fibreCentreSurfaceIdeal y=I := fibreCentreSurfaceChartModel I hom i live
  obtain ⟨σ,q,irr,_,kernel⟩ := fibreCentreConeChartEquation I dim hom i live
  let ρ := surfaceLabels i σ
  let t := genericPoint J (σ 3)
  let u (j : Fin 3) := genericPoint J (σ j.castSucc)
  let S := fibreCentreSurfaceIdeal (fibreCentrePointFrame t u)
  have locus (z : Fin 5 → ℂ) : z∈zeroLocus ℂ I ↔ z ∘ ρ∈zeroLocus ℂ S := by
    rw [←recovers]
    simpa only [y,ρ,frameOrder] using fibreCentreSurfaceRelabelLocus y ρ z
  obtain ⟨G,h,hG,lift,_,inc,gen⟩ := fibreCentreGlobalFromChart t u q irr kernel
  obtain ⟨hit,principal⟩ := fibreCentreRelabelHypersurface I S ρ locus G inc gen
  refine ⟨fibreCentreRelabel ρ G,h,fibreCentreRelabelDegree ρ G hG,?_,hit,principal⟩
  intro zero
  have all := (fibreCentreBracketFrameEq _ 0).mp (zero.trans (map_zero _).symm)
  have plain : fibreCentreBracketMap G=fibreCentreBracketMap 0 := by
    apply (fibreCentreBracketFrameEq ..).mpr
    intro v w
    have back (f : Fin 5 → ℂ) : (f ∘ ρ.symm) ∘ ρ=f := funext fun j => congrArg f (ρ.symm_apply_apply j)
    simpa only [fibreCentreRelabelValue,back,map_zero] using all (v ∘ ρ.symm) (w ∘ ρ.symm)
  exact irr.ne_zero (lift.symm.trans ((fibreCentreChartOfBracketEq plain).trans (map_zero _)))

end
end SquareFreeQuintic
