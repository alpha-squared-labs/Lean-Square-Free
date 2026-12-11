/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreFramedLimitProportion
public import SquareFreeQuintic.Geometry.Fibres.Centres.Pencils.FibreCentreMatrixLineValues
public import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreFrameOpen
public import SquareFreeQuintic.Geometry.Fibres.Centres.Chow.FibreCentreDensePlaneIdentity
import Mathlib.Tactic

/-! Identification of the global Chow coefficient limit with the actual scheme cycle on a common chart. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- When a common affine chart contains the generic points of the moving
surfaces and of every top component of the coefficient scheme, its nonzero
Chow coefficient limit represents exactly the fundamental cycle of that
scheme, with its actual generic lengths, in the global Grassmannian. -/
theorem fibreCentreChartLimitCycle (I : ℕ → Ideal A) [∀ n,(I n).IsPrime]
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n)
    (dim : ∀ n,affineDimension (I n)=3) (e : ℕ) (deg : ∀ n,affineDegree (I n)=(e:ℚ))
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ e) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ e)
    (degree : ∀ n,(P n).val.IsHomogeneous e) (inc : ∀ n,fibreCentreLineIncidence (I n) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (qLive : fibreCentreBracketMap Q.val≠0) (i : Fin 5) (src : ∀ n,X i∉I n)
    (dimJ : affineDimension (fibreCentreCoefficientIdeal I)=3)
    (degJ : affineDegree (fibreCentreCoefficientIdeal I)=(e:ℚ))
    (live : ∀ p : PrimeSpectrum A,fibreCentreCoefficientIdeal I≤p.asIdeal → affineDimension p.asIdeal=3 → X i∉p.asIdeal) :
    let J := fibreCentreCoefficientIdeal I
    ∃ (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q.val),
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      ∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        (Z.degree p:ℚ)=affineDegree p.val.asIdeal := by
  classical
  intro J
  obtain ⟨T,G,Z,top,part,_,ng,prod,sections⟩ := fibreCentreMovingSectionProduct I hom dim e deg i src dimJ degJ live
  have partLive (p : T) : X i∉Z.ideal p := (part p).1 ▸ live p.val ((top _).mp p.property).1 ((top _).mp p.property).2
  let good (z t : Fin 5 → ℂ) := ∀ B : FibreCentreAffinePlaneFrame i (fibreCentreLinearEquation z) (fibreCentreLinearEquation t),
    let R := aeval (R := ℂ) (fibreCentreLineRestriction (fibreCentreFrameBasis B))
    ∀ u v : Fin 3 → ℂ,eval u (R Q.val)*eval v (R G)=eval u (R G)*eval v (R Q.val)
  have dense : fibreCentrePairDense good := by
    intro D nz E ok
    obtain ⟨z,t,hz,ht,moving,_,parts,norm⟩ := sections D nz E ok
    refine ⟨z,t,hz,ht,fun B => ?_⟩
    exact fibreCentreFramedLimitProportion I hom e P Q degree inc conv G Z prod i src partLive _ _ B moving parts (fun f => (norm f).2)
  obtain ⟨c,nc,global⟩ := fibreCentreDensePlaneIdentity Q.val G qLive ng (by
    intro D nz
    obtain ⟨F,S,pivot,inv,ok,ker,hit⟩ := fibreCentreDensePlaneFrames i good dense D nz
    obtain ⟨B,basis⟩ := fibreCentreMatrixPlaneFrame i F pivot inv
    exact ⟨Function.uncurry S,hit,fibreCentreMatrixLineValues F inv S ker _ basis Q.val G (ok B)⟩)
  obtain ⟨Z',ideals,weights,degrees,_⟩ := fibreCentreCycleOfBracketScalar Q.val G Z c nc global
  exact ⟨T,Z',top,by simpa only [ideals,weights,degrees] using part⟩

end
end SquareFreeQuintic
