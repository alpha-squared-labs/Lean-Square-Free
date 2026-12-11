/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Limits.FibreCentreLinearScheme
import Mathlib.Tactic

/-! The nonzero Chow limit of a fixed-degree sequence with its full-degree Hilbert limit. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Finset Filter OAI.QuarticPowerFree
open scoped Topology
noncomputable section
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

/-- The limiting Chow form represents the fundamental cycle of the original
coefficient-limit ideal, including every top prime with its generic length.
The assertion concerns the prescribed sequence and the prescribed limit. -/
theorem fibreCentreLimitSchemeCycle (I : ℕ → Ideal A) [∀ n,(I n).IsPrime]
    (hom : ∀ n f,f∈I n → ∀ j,homogeneousComponent j f∈I n)
    (dim : ∀ n,affineDimension (I n)=3) (d : ℕ) (deg : ∀ n,affineDegree (I n)=(d:ℚ))
    (P : ℕ → restrictTotalDegree FibreCentrePluckerIndex ℂ d) (Q : restrictTotalDegree FibreCentrePluckerIndex ℂ d)
    (degree : ∀ n,(P n).val.IsHomogeneous d) (inc : ∀ n,fibreCentreLineIncidence (I n) (P n).val)
    (conv : ∀ s,Tendsto (fun n => (P n).val.coeff s) atTop (𝓝 (Q.val.coeff s)))
    (hq : Q.val.IsHomogeneous d) (live : ∃ v w : Fin 5 → ℂ,eval (fibreCentreMinors v w) Q.val≠0)
    (dimJ : affineDimension (fibreCentreCoefficientIdeal I)=3) (degJ : affineDegree (fibreCentreCoefficientIdeal I)=(d:ℚ)) :
    let J := fibreCentreCoefficientIdeal I
    ∃ (T : Finset (PrimeSpectrum A)) (Z : FibreCentreSurfaceCycle T Q.val),
      (∀ p,p∈T ↔ J≤p.asIdeal ∧ affineDimension p.asIdeal=3) ∧
      ∀ p : T,Z.ideal p=p.val.asIdeal ∧ (Z.weight p:ℕ∞)=coneLocalQuotientLength J p.val ∧
        (Z.degree p:ℚ)=affineDegree p.val.asIdeal := by
  classical
  intro J
  let family : ℕ ⊕ Unit → Ideal A := Sum.elim I (fun _ => J)
  obtain ⟨F,inv,chart⟩ := fibreCentreCommonLinearFrame family (by
    rintro (n|u); exact hom n; exact fibreCentreCoefficientIdealHomogeneous I hom) (by
    rintro (n|u); exact dim n; exact dimJ)
  let e := fibreCentreLinearCoordinates F inv
  let φ := e.toRingEquiv.toRingHom
  let H (n) := (I n).map φ
  let HJ := fibreCentreCoefficientIdeal H
  have same : HJ=J.map φ := fibreCentreLinearLimitIdeal F inv I
  have srcDim (n) : affineDimension (H n)=3 := (fibreCentreLinearDegree F inv _).1.trans (dim n)
  let _ : ∀ n,(H n).IsPrime := fun n => by
    change ((I n).map (e.toRingEquiv : A →+* A)).IsPrime
    rw [Ideal.map_comap_of_equiv]; infer_instance
  let tr (p : Pl) (hp : p.IsHomogeneous d) : restrictTotalDegree FibreCentrePluckerIndex ℂ d :=
    ⟨fibreCentreBracketPull F p,(mem_restrictTotalDegree ..).mpr (fibreCentreBracketPullDegree F hp).totalDegree_le⟩
  have trLive : fibreCentreBracketMap (tr Q.val hq).val≠0 := by
    obtain ⟨v,w,nz⟩ := live
    let v' := F⁻¹ *ᵥ v
    let w' := F⁻¹ *ᵥ w
    intro zero
    have eqn := fibreCentreBracketAt (fun s : Fin 5 × Fin 2 => ![v' s.1,w' s.1] s.2) (tr Q.val hq).val
    rw [zero,map_zero] at eqn
    change 0=eval (fibreCentreMinors v' w') (fibreCentreBracketPull F Q.val) at eqn
    dsimp only [v',w'] at eqn
    rw [fibreCentreBracketPullEval,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv F inv,
      Matrix.one_mulVec,Matrix.one_mulVec] at eqn
    exact nz eqn.symm
  apply fibreCentreLinearCycleDescent F inv J Q.val
  rw [←same]
  refine fibreCentreChartLimitCycle H (fun n => fibreCentreLinearIdealHom F inv _ (hom n)) srcDim d
    (fun n => (fibreCentreLinearDegree F inv _).2.trans (deg n)) (fun n => tr _ (degree n)) (tr _ hq)
    (fun n => fibreCentreBracketPullDegree F (degree n)) (fun n => fibreCentreLinearIncidence F inv _ _ (inc n))
    ?_ trLive 0 ?_ ?_ ?_ ?_
  · intro s
    exact fibreCentreCoefficientFunctional ((lcoeff ℂ s).comp (fibreCentreBracketPull F).toLinearMap)
      (fun n => (P n).val) Q.val (fun n => (degree n).totalDegree_le) hq.totalDegree_le conv
  · intro n
    exact chart (.inl n) ⟨H n,inferInstance⟩ le_rfl (srcDim n)
  · change affineDimension HJ=3; rw [same]; exact (fibreCentreLinearDegree F inv J).1.trans dimJ
  · change affineDegree HJ=(d:ℚ); rw [same]; exact (fibreCentreLinearDegree F inv J).2.trans degJ
  · intro p sub dp
    exact chart (.inr ()) p (same ▸ sub) dp

end
end SquareFreeQuintic
