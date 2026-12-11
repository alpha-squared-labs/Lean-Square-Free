/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonResidualNonzero
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
import Mathlib.Tactic

/-! The equations on all five coordinate planes can be compared in one chart. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private theorem chartEquationScalar (D : Branch K) (c : Fin 5 → ℂ)
    (live : ∀ i,c i ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (e e' : Equiv.Perm (Fin 5)) (F F' : P₄) (hom : F.IsHomogeneous 3) (hom' : F'.IsHomogeneous 3)
    (nz : F ≠ 0) (nz' : F' ≠ 0)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (kernel' : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e') P = 0 ↔ F' ∣ P) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ w : Fin 5 → ℂ, (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e') F' = t*aeval (w ∘ cubicCommonPlaneCoordinates e) F := by
  let U := cubicCommonPlaneCoordinates e
  let U' := cubicCommonPlaneCoordinates e'
  let G := aeval (cubicCommonSpaceLift e c (X : Fin 4 → P₄)) (rename U' F')
  have value {R : Type} [CommRing R] [Algebra ℂ R] (w : Fin 5 → R)
      (h : ∑ k,algebraMap ℂ R (c k)*w k = 0) : aeval (w ∘ U) G = aeval (w ∘ U') F' := by
    rw [evalLift e c (live _) w h,aeval_rename]
  have hG : G.IsHomogeneous 3 := by
    have hl (j : Fin 5) : (cubicCommonSpaceLift e c (X : Fin 4 → P₄) j).IsHomogeneous 1 := by
      obtain ⟨k,rfl⟩ := e.surjective j
      exact liftHomogeneous e c k
    simpa only [one_mul] using (hom'.rename_isHomogeneous (f := U')).aeval
      (cubicCommonSpaceLift e c X) hl
  have nonzero : G ≠ 0 := by
    intro zero
    let w := cubicCommonSpaceLift e' c (X : Fin 4 → P₄)
    have atX := value w (cubicCommonSpaceLiftRelation e' c (live _) (X : Fin 4 → P₄))
    have back : w ∘ U' = (X : Fin 4 → P₄) := cubicCommonSpaceLiftProjection e' c X
    rw [back,aeval_X_left_apply,zero,map_zero] at atX
    exact nz' atX.symm
  have vanish := (kernel' F').mpr dvd_rfl
  rw [fibreCentreRayHomogeneous _ _ _ hom',mul_eq_zero] at vanish
  have van := Polynomial.C_eq_zero.mp (vanish.resolve_right (pow_ne_zero _ Polynomial.X_ne_zero))
  have gen : aeval (D.a ∘ U) G = 0 := (value D.a (by simpa [Algebra.smul_def] using relation)).trans van
  obtain ⟨T,hT⟩ := (kernel G).mp (by
    change fibreCentreRayMap (D.a ∘ U) G = 0
    rw [fibreCentreRayHomogeneous _ _ _ hG,gen,Polynomial.C_0,zero_mul])
  have tNz : T ≠ 0 := by
    intro zero
    exact nonzero (by rw [hT,zero,mul_zero])
  have deg : T.totalDegree = 0 := by
    have same := congrArg MvPolynomial.totalDegree hT
    rw [hG.totalDegree nonzero,totalDegree_mul_of_isDomain nz tNz,hom.totalDegree nz] at same
    omega
  have tC := totalDegree_eq_zero_iff_eq_C.mp deg
  refine ⟨T.coeff 0,fun zero => tNz (by rw [tC,zero,C_0]),fun w onH => ?_⟩
  change aeval (w ∘ U') F' = T.coeff 0 * aeval (w ∘ U) F
  have coeffValue : aeval (w ∘ U) T = T.coeff 0 := by
    conv_lhs => rw [tC,aeval_C,Algebra.algebraMap_self,RingHom.id_apply]
  rw [←value w (by simpa using onH),hT,map_mul,coeffValue,mul_comm]

set_option maxHeartbeats 1100000 in
/-- A fixed principal equation of the actual cubic gives the two nonzero
residual coefficients in each of its five coordinate planes. -/
theorem cubicCommonFixedEquationPlaneResidual (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (c : Fin 5 → ℂ) (live : ∀ i,c i ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (e : Equiv.Perm (Fin 5))
    (curves : ∀ p : Fin 5, 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p),X (e (p+1))}))
    (descents : ∀ t : Fin 5, ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
      (∀ p,π (e p) = e (p+t)) ∧
      (∀ c,τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      ∀ k,σ (D.θ k) = D.θ (π k) ∧ τ (D.a k) = D.a (π k)/D.a (π 0) ∧
        τ (D.b k) = D.b (π k)/D.b (π 0))
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2)
    (F : P₄) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (kernel : ∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (p : Fin 5) :
    ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w : Fin 5 → ℂ, w (e p) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        w (e (p+1))*w (e (p+4))*(A*w (e (p+2))+B*w (e (p+3))) := by
  let r := (Equiv.addLeft p).trans e
  have r_eq (k : Fin 5) : r k = e (p+k) := rfl
  have lines (k : Fin 5) : 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (r k),X (r (k+1))}) := by
    simpa only [r_eq,add_assoc] using curves (p+k)
  have descend (t : Fin 5) : ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
      (∀ k,π (r k) = r (k+t)) ∧
      (∀ c,τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      ∀ k,σ (D.θ k) = D.θ (π k) ∧ τ (D.a k) = D.a (π k)/D.a (π 0) ∧
        τ (D.b k) = D.b (π k)/D.b (π 0) := by
    obtain ⟨σ,τ,π,shift,coef,fixed,actions⟩ := descents t
    exact ⟨σ,τ,π,fun k => by simpa only [r_eq,add_assoc] using shift (p+k),coef,fixed,actions⟩
  obtain ⟨F',hom',irr',kernel',A,B,anz,bnz,formula⟩ :=
    cubicCommonPlaneResidualNonzero D full mixed three c live relation r lines descend rows
  obtain ⟨t,tnz,scalar⟩ :=
    chartEquationScalar D c live relation e r F F' hom hom' irr.ne_zero irr'.ne_zero kernel kernel'
  refine ⟨A/t,B/t,div_ne_zero anz tnz,div_ne_zero bnz tnz,fun w zero onH => ?_⟩
  have fact := formula w (by simpa only [r_eq,add_zero] using zero) onH
  rw [scalar w onH] at fact
  simp only [r_eq] at fact
  calc
    aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        t⁻¹*(t*aeval (w ∘ cubicCommonPlaneCoordinates e) F) := by rw [←mul_assoc,inv_mul_cancel₀ tnz,one_mul]
    _ = _ := by rw [fact]; ring

end
end SquareFreeQuintic
