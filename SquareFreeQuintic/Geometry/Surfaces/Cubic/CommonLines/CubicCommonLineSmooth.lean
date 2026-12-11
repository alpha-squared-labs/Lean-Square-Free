/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonFixedEquation
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPlaneCycle
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonPlaneDifferential
import Mathlib.Tactic

/-! The Jacobian criterion on the five lines of the actual cubic. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "P₄" => MvPolynomial (Fin 4) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private def normalizedCoordinate (e : Equiv.Perm (Fin 5)) (c w : V) (i : Fin 5) : ℂ :=
  c (e i)*w (e i)

private def rawCycleVector (e : Equiv.Perm (Fin 5)) (c : V) (p : Fin 5) (z : V) : V :=
  fun k => z (((Equiv.addLeft p).trans e).symm k)/c k

private theorem normalizedRawCycleVector (e : Equiv.Perm (Fin 5)) (c : V) (live : ∀ k,c k ≠ 0)
    (p : Fin 5) (z : V) (k : Fin 5) :
    normalizedCoordinate e c (rawCycleVector e c p z) (p+k) = z k := by
  change c (((Equiv.addLeft p).trans e) k) *
    (z (((Equiv.addLeft p).trans e).symm (((Equiv.addLeft p).trans e) k)) /
      c (((Equiv.addLeft p).trans e) k)) = _
  rw [Equiv.symm_apply_apply,mul_div_cancel₀ _ (live _)]

private theorem sumCyclicCoordinates (y : V) (p : Fin 5) :
    (∑ j,y j) = y p+y (p+1)+y (p+2)+y (p+3)+y (p+4) := by
  rw [←Equiv.sum_comp (Equiv.addLeft p) y,Fin.sum_univ_castSucc,Fin.sum_univ_four]
  change y (p+0)+y (p+1)+y (p+2)+y (p+3)+y (p+4) = _
  rw [add_zero]

private theorem rawCycleVectorLinear (e : Equiv.Perm (Fin 5)) (c : V) (live : ∀ k,c k ≠ 0)
    (p : Fin 5) (z : V) (sum : ∑ k,z k = 0) : ∑ k,c k*rawCycleVector e c p z k = 0 := by
  calc
    (∑ k,c k*rawCycleVector e c p z k) = ∑ k,normalizedCoordinate e c (rawCycleVector e c p z) (p+k) :=
      (Equiv.sum_comp ((Equiv.addLeft p).trans e) _).symm
    _ = ∑ k,z k := sum_congr rfl fun k _ => normalizedRawCycleVector e c live p z k
    _ = 0 := sum

private theorem compatiblePlaneCoefficients (F : P₄) (e : Equiv.Perm (Fin 5)) (c : V)
    (live : ∀ k,c k ≠ 0) (A B : V)
    (plane : ∀ i (w : V), w (e i) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        normalizedCoordinate e c w (i+1)*normalizedCoordinate e c w (i+4)*
          (A i*normalizedCoordinate e c w (i+2)+B i*normalizedCoordinate e c w (i+3)))
    (p : Fin 5) : B p = A (p+2) := by
  let z : V := ![0,1,0,1,-2]
  let w := rawCycleVector e c p z
  let y := normalizedCoordinate e c w
  have h (k : Fin 5) : y (p+k) = z k := normalizedRawCycleVector e c live p z k
  have y0 : y p = 0 := by simpa [z] using h 0
  have y1 : y (p+1) = 1 := h 1
  have y2 : y (p+2) = 0 := h 2
  have y3 : y (p+3) = 1 := h 3
  have y4 : y (p+4) = -2 := h 4
  have onH : ∑ k,c k*w k = 0 := rawCycleVectorLinear e c live p z (by
    rw [sumCyclicCoordinates z 0]
    norm_num [z])
  have v0 := plane p w ((mul_eq_zero.mp y0).resolve_left (live _)) onH
  have v2 := plane (p+2) w ((mul_eq_zero.mp y2).resolve_left (live _)) onH
  change aeval (w ∘ cubicCommonPlaneCoordinates e) F =
    y (p+1)*y (p+4)*(A p*y (p+2)+B p*y (p+3)) at v0
  change aeval (w ∘ cubicCommonPlaneCoordinates e) F =
    y ((p+2)+1)*y ((p+2)+4)*(A (p+2)*y ((p+2)+2)+B (p+2)*y ((p+2)+3)) at v2
  simp only [add_assoc,show (2+1 : Fin 5)=3 from rfl,show (2+4 : Fin 5)=1 from rfl,
    show (2+2 : Fin 5)=4 from rfl,show (2+3 : Fin 5)=0 from rfl,add_zero,y0,y1,y2,y3,y4] at v0 v2
  linear_combination -(v0.symm.trans v2)/2

set_option maxHeartbeats 1000000 in
private theorem planeDerivativesAtSingularity (F : P₄) (e : Equiv.Perm (Fin 5)) (c : V)
    (live : ∀ k,c k ≠ 0) (A B : V)
    (plane : ∀ i (w : V), w (e i) = 0 → (∑ k,c k*w k = 0) →
      aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        normalizedCoordinate e c w (i+1)*normalizedCoordinate e c w (i+4)*
          (A i*normalizedCoordinate e c w (i+2)+B i*normalizedCoordinate e c w (i+3)))
    (p : Fin 5) (w : V) (nonzero : w ≠ 0) (zeroP : w (e p) = 0) (zeroNext : w (e (p+1)) = 0)
    (onH : ∑ k,c k*w k = 0)
    (singular : ∀ v : V, (∑ k,c k*v k = 0) →
      aeval (cubicDualPoint w v ∘ cubicCommonPlaneCoordinates e) F = 0) :
    ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x+y+z = 0 ∧
      z*(A p*x+B p*y) = 0 ∧ x*(A (p+1)*y+B (p+1)*z) = 0 := by
  let y := normalizedCoordinate e c w
  have y0 : y p = 0 := by simp [y,normalizedCoordinate,zeroP]
  have y1 : y (p+1) = 0 := by simp [y,normalizedCoordinate,zeroNext]
  have sumY : ∑ k,y k = 0 := (Equiv.sum_comp e (fun k => c k*w k)).trans onH
  rw [sumCyclicCoordinates y p,y0,y1,zero_add,zero_add] at sumY
  have tail : y (p+2) ≠ 0 ∨ y (p+3) ≠ 0 ∨ y (p+4) ≠ 0 := by
    by_contra! h
    apply nonzero
    funext k
    obtain ⟨j,rfl⟩ := ((Equiv.addLeft p).trans e).surjective k
    have van (j : Fin 5) : y (p+j) = 0 := by
      fin_cases j
      · change y (p+0) = 0
        rwa [add_zero]
      · exact y1
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    exact (mul_eq_zero.mp (van j)).resolve_left (live _)
  refine ⟨y (p+2),y (p+3),y (p+4),tail,sumY,?_,?_⟩
  · let z : V := ![0,1,-1,0,0]
    let v := rawCycleVector e c p z
    have h (k : Fin 5) : normalizedCoordinate e c v (p+k) = z k := normalizedRawCycleVector e c live p z k
    have sumV : ∑ k,c k*v k = 0 := rawCycleVectorLinear e c live p z (by
      rw [sumCyclicCoordinates z 0]
      norm_num [z])
    have v0 : c (e p)*v (e p) = 0 := by simpa [z,normalizedCoordinate] using h 0
    have v1 : c (e (p+1))*v (e (p+1)) = 1 := h 1
    exact cubicCommonPlaneFactorDerivative F (cubicCommonPlaneCoordinates e) c
      (e p) (e (p+1)) (e (p+4)) (e (p+2)) (e (p+3)) (A p) (B p)
      (plane p) w v zeroP ((mul_eq_zero.mp v0).resolve_left (live _)) onH sumV y1 v1 (singular v sumV)
  · let z : V := ![1,0,-1,0,0]
    let v := rawCycleVector e c p z
    have h (k : Fin 5) : normalizedCoordinate e c v (p+k) = z k := normalizedRawCycleVector e c live p z k
    have sumV : ∑ k,c k*v k = 0 := rawCycleVectorLinear e c live p z (by
      rw [sumCyclicCoordinates z 0]
      norm_num [z])
    have v1 : c (e (p+1))*v (e (p+1)) = 0 := h 1
    have v0 : c (e p)*v (e p) = 1 := by simpa [z,normalizedCoordinate] using h 0
    have reversed (u : V) (uz : u (e (p+1)) = 0) (ul : ∑ k,c k*u k = 0) :
        aeval (u ∘ cubicCommonPlaneCoordinates e) F =
          normalizedCoordinate e c u p*normalizedCoordinate e c u (p+2)*
            (A (p+1)*normalizedCoordinate e c u (p+3)+B (p+1)*normalizedCoordinate e c u (p+4)) := by
      simpa only [add_assoc,show (1+1 : Fin 5)=2 from rfl,show (1+4 : Fin 5)=0 from rfl,
        show (1+2 : Fin 5)=3 from rfl,show (1+3 : Fin 5)=4 from rfl,add_zero,
        mul_comm (normalizedCoordinate e c u (p+2)) (normalizedCoordinate e c u p)]
        using plane (p+1) u uz ul
    exact cubicCommonPlaneFactorDerivative F (cubicCommonPlaneCoordinates e) c
      (e (p+1)) (e p) (e (p+2)) (e (p+3)) (e (p+4)) (A (p+1)) (B (p+1))
      reversed w v zeroNext ((mul_eq_zero.mp v1).resolve_left (live _)) onH sumV y0 v0 (singular v sumV)

set_option maxHeartbeats 1600000 in
/-- Each nonzero point on one of the five common lines of the actual left
image has a nonzero transverse differential in its spanning three-space. -/
theorem cubicCommonLineSmooth (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (c : V) (live : ∀ k,c k ≠ 0) (relation : ∑ k,c k • D.a k = 0)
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
    (p : Fin 5) (w : V) (nonzero : w ≠ 0) (onImage : fibreCentreOnProjectedSurface D.a w)
    (zeroP : w (e p) = 0) (zeroNext : w (e (p+1)) = 0) :
    ∃ v : V, (∑ k,c k*v k = 0) ∧ aeval (cubicDualPoint w v ∘ cubicCommonPlaneCoordinates e) F ≠ 0 := by
  classical
  by_contra no
  let U := cubicCommonPlaneCoordinates e
  have allTangent (v : V) (onH : ∑ k,c k*v k = 0) : v ∈ cubicAffineTangent D.a w := by
    apply (cubicCommonTangentEquation D e c (live _) relation F hom kernel w v onImage
      (cubicCommonPointHyperplane D c relation w onImage) onH).mpr
    exact not_ne_iff.mp (fun nonvanishing => no ⟨v,onH,nonvanishing⟩)
  have translates (q : Fin 5) : ∃ z : V, z ≠ 0 ∧ fibreCentreOnProjectedSurface D.a z ∧
      z (e q) = 0 ∧ z (e (q+1)) = 0 ∧
      ∀ v : V, (∑ k,c k*v k = 0) → v ∈ cubicAffineTangent D.a z := by
    let t := q-p
    obtain ⟨σ,τ,π,shift,coeff,_,act⟩ := descents t
    let z : V := fun k => σ (w (π.symm k))
    obtain ⟨onZ,tangentZ⟩ := cubicCommonTangentTransport D c relation σ.toRingEquiv τ π coeff
      (fun k => (act k).2.1) w onImage allTangent
    have moved (k : Fin 5) : z (e (k+t)) = σ (w (e k)) := by
      dsimp only [z]
      rw [←shift k,Equiv.symm_apply_apply]
    have toQ : p+t = q := by dsimp [t]; rw [add_comm,sub_add_cancel]
    have toNext : (p+1)+t = q+1 := by rw [add_right_comm,toQ]
    refine ⟨z,?_,onZ,?_,?_,tangentZ⟩
    · intro vanish
      apply nonzero
      funext k
      apply σ.injective
      simpa only [z,Equiv.symm_apply_apply,Pi.zero_apply,map_zero] using congrFun vanish (π k)
    · rw [←toQ,moved,zeroP,map_zero]
    · rw [←toNext,moved,zeroNext,map_zero]
  choose a b aLive bLive sectionAt using
    cubicCommonFixedEquationPlaneResidual D full mixed three c live relation e curves descents rows F hom irr kernel
  let A (q : Fin 5) := a q/(c (e (q+1))*c (e (q+4))*c (e (q+2)))
  let B (q : Fin 5) := b q/(c (e (q+1))*c (e (q+4))*c (e (q+3)))
  have A_live (q : Fin 5) : A q ≠ 0 := div_ne_zero (aLive q) (mul_ne_zero (mul_ne_zero (live _) (live _)) (live _))
  have B_live (q : Fin 5) : B q ≠ 0 := div_ne_zero (bLive q) (mul_ne_zero (mul_ne_zero (live _) (live _)) (live _))
  let y := normalizedCoordinate e c
  have plane (q : Fin 5) (z : V) (zz : z (e q) = 0) (onH : ∑ k,c k*z k = 0) :
      aeval (z ∘ U) F = y z (q+1)*y z (q+4)*(A q*y z (q+2)+B q*y z (q+3)) := by
    rw [sectionAt q z zz onH]
    dsimp only [A,B,y,normalizedCoordinate]
    field_simp [live]
  apply cubicCommonPlaneCycleObstruction A B A_live B_live (compatiblePlaneCoefficients F e c live A B plane)
  intro q
  obtain ⟨z,zNonzero,onZ,z0,z1,tangent⟩ := translates q
  have onH := cubicCommonPointHyperplane D c relation z onZ
  exact planeDerivativesAtSingularity F e c live A B plane q z zNonzero z0 z1 onH (fun v vH =>
    (cubicCommonTangentEquation D e c (live _) relation F hom kernel z v onZ onH vH).mp (tangent v vH))

end
end SquareFreeQuintic
