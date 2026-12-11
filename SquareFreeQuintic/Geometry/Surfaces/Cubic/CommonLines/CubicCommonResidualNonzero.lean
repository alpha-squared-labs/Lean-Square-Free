/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import Mathlib.Tactic

/-! The two residual coefficients are both nonzero. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree Fin.NatCast
noncomputable section

local notation "P₄" => MvPolynomial (Fin 4) ℂ
local notation "P₅" => MvPolynomial (Fin 5) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

/-- A linear relation at the generic point holds at every point of the left image. -/
theorem cubicCommonPointHyperplane (D : Branch K) (c : Fin 5 → ℂ)
    (relation : ∑ k,c k • D.a k = 0) (w : Fin 5 → ℂ)
    (onImage : fibreCentreOnProjectedSurface D.a w) : ∑ k,c k*w k = 0 := by
  let L : P₅ := ∑ k,C (c k)*X k
  have hom : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun k _ => isHomogeneous_C_mul_X (c k) k)
  have van : aeval D.a L = 0 := by
    simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def] using relation
  simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply]
    using onImage L 1 hom van

private theorem pointWithDiagonalZeros (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (live : ∀ i,c i ≠ 0) (k : Fin 5) (diagonal : k = 2 ∨ k = 3) :
    ∃ w : Fin 5 → ℂ, (∑ i,c i*w i = 0) ∧ ∀ p : Fin 5, w (e p) = 0 ↔ p = 0 ∨ p = k := by
  have make (v : Fin 5 → ℂ) (sum : ∑ p,v p = 0)
      (zeros : ∀ p : Fin 5,v p = 0 ↔ p = 0 ∨ p = k) :
      ∃ w : Fin 5 → ℂ, (∑ i,c i*w i = 0) ∧ ∀ p : Fin 5,w (e p) = 0 ↔ p = 0 ∨ p = k := by
    let w (i : Fin 5) := v (e.symm i)/c i
    refine ⟨w,?_,fun p => ?_⟩
    · calc
        (∑ i,c i*w i) = ∑ i,v (e.symm i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [w]
          field_simp [live i]
        _ = 0 := (Equiv.sum_comp e.symm v).trans sum
    · simpa [w,live] using zeros p
  rcases diagonal with rfl | rfl
  · refine make ![0,1,0,1,-2] ?_ (fun p => ?_)
    · rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
      norm_num
    · fin_cases p <;> norm_num
  · refine make ![0,1,1,0,-2] ?_ (fun p => ?_)
    · rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
      norm_num
    · fin_cases p <;> norm_num

set_option maxHeartbeats 1300000 in
/-- The extra line produced by a zero residual coefficient would give
points with both diagonal zero pairs after an actual translation of the
numbering. The residual formula excludes this. -/
theorem cubicCommonPlaneResidualNonzero (D : Branch K) (full : fullProjections D 2)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (three : d 0 = 3)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (e : Equiv.Perm (Fin 5))
    (curves : ∀ p : Fin 5, 1 < affineDimension
      (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (e p),X (e (p+1))}))
    (descents : ∀ t : Fin 5, ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5)),
      (∀ p,π (e p) = e (p+t)) ∧
      (∀ c,τ (algebraMap ℂ K c) = algebraMap ℂ K (σ c)) ∧ τ D.n = D.n ∧
      ∀ k,σ (D.θ k) = D.θ (π k) ∧ τ (D.a k) = D.a (π k)/D.a (π 0) ∧
        τ (D.b k) = D.b (π k)/D.b (π 0))
    (rows : ∀ I : Fin 3 ↪ Fin 5, ∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ finrank (pairedField D I) K*s ≤ 2) :
    ∃ F : P₄, F.IsHomogeneous 3 ∧ Irreducible F ∧
      (∀ P : P₄, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P) ∧
      ∃ A B : ℂ, A ≠ 0 ∧ B ≠ 0 ∧ ∀ w : Fin 5 → ℂ, w (e 0) = 0 → (∑ k,c k*w k = 0) →
        aeval (w ∘ cubicCommonPlaneCoordinates e) F =
          w (e 1)*w (e 4)*(A*w (e 2)+B*w (e 3)) := by
  obtain ⟨F,hom,irr,kernel,A,B,ab,formula⟩ :=
    cubicCommonPlaneResidual D full mixed three c live relation e curves rows
  have residual (w : Fin 5 → ℂ) (zero : w (e 0) = 0) (onH : ∑ k,c k*w k = 0) :
      aeval (w ∘ cubicCommonPlaneCoordinates e) F =
        w (e 1)*w (e 4)*(A*w (e 2)+B*w (e 3)) := by
    have same := cubicCommonPlaneLiftReconstruct e c (live _) w zero onH
    simpa only [same,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      using formula ![w (e 1),w (e 2),w (e 4)]
  have member (w : Fin 5 → ℂ) (onH : ∑ k,c k*w k = 0) :
      fibreCentreOnProjectedSurface D.a w ↔ aeval (w ∘ cubicCommonPlaneCoordinates e) F = 0 :=
    cubicCommonSpaceEquationAtPoint D e c (live _) relation F hom kernel w onH
  have move (w : Fin 5 → ℂ) (on : fibreCentreOnProjectedSurface D.a w)
      (k t : Fin 5) (zeros : ∀ p : Fin 5,w (e p) = 0 ↔ p = 0 ∨ p = k) :
      ∃ w' : Fin 5 → ℂ, fibreCentreOnProjectedSurface D.a w' ∧
        ∀ p : Fin 5,w' (e p) = 0 ↔ p = t ∨ p = k+t := by
    obtain ⟨σ,τ,π,step,coeff,_,action⟩ := descents t
    let w' (i : Fin 5) := σ (w (π.symm i))
    have on' : fibreCentreOnProjectedSurface D.a w' :=
      (moveSurfacePoint D σ.toRingEquiv τ π coeff (fun i => (action i).2.1) w).mpr on
    refine ⟨w',on',fun p => ?_⟩
    have index : π (e (p-t)) = e p := by rw [step,sub_add_cancel]
    have back : π.symm (e p) = e (p-t) := by rw [← index,Equiv.symm_apply_apply]
    simp only [w',back,map_eq_zero_iff σ σ.injective,zeros,sub_eq_iff_eq_add,zero_add]
  have residualZero (w : Fin 5 → ℂ) (on : fibreCentreOnProjectedSurface D.a w)
      (zero : w (e 0) = 0) (left : w (e 1) ≠ 0) (right : w (e 4) ≠ 0) :
      A*w (e 2)+B*w (e 3) = 0 := by
    have onH := cubicCommonPointHyperplane D c relation w on
    have van := (member w onH).mp on
    rw [residual w zero onH] at van
    exact (mul_eq_zero.mp van).resolve_left (mul_ne_zero left right)
  have aNonzero : A ≠ 0 := by
    intro zeroA
    have nzB := ab.resolve_left (not_not_intro zeroA)
    obtain ⟨w,onH,zeros⟩ := pointWithDiagonalZeros e c live 3 (Or.inr rfl)
    have w0 := (zeros 0).mpr (Or.inl rfl)
    have w3 := (zeros 3).mpr (Or.inr rfl)
    have on := (member w onH).mpr (by rw [residual w w0 onH,zeroA,w3]; ring)
    obtain ⟨w',on',zeros'⟩ := move w on 3 2 zeros
    have shape (p : Fin 5) : w' (e p) = 0 ↔ p = 2 ∨ p = 0 :=
      zeros' p
    have nz1 : w' (e 1) ≠ 0 := fun h => by simpa using (shape 1).mp h
    have nz3 : w' (e 3) ≠ 0 := fun h => by simpa using (shape 3).mp h
    have nz4 : w' (e 4) ≠ 0 := fun h => by simpa using (shape 4).mp h
    have vanish := residualZero w' on' ((shape 0).mpr (Or.inr rfl)) nz1 nz4
    exact mul_ne_zero nzB nz3 (by simpa [zeroA] using vanish)
  have bNonzero : B ≠ 0 := by
    intro zeroB
    obtain ⟨w,onH,zeros⟩ := pointWithDiagonalZeros e c live 2 (Or.inl rfl)
    have w0 := (zeros 0).mpr (Or.inl rfl)
    have w2 := (zeros 2).mpr (Or.inr rfl)
    have on := (member w onH).mpr (by rw [residual w w0 onH,zeroB,w2]; ring)
    obtain ⟨w',on',zeros'⟩ := move w on 2 3 zeros
    have shape (p : Fin 5) : w' (e p) = 0 ↔ p = 3 ∨ p = 0 :=
      zeros' p
    have nz1 : w' (e 1) ≠ 0 := fun h => by simpa using (shape 1).mp h
    have nz2 : w' (e 2) ≠ 0 := fun h => by simpa using (shape 2).mp h
    have nz4 : w' (e 4) ≠ 0 := fun h => by simpa using (shape 4).mp h
    have vanish := residualZero w' on' ((shape 0).mpr (Or.inr rfl)) nz1 nz4
    exact mul_ne_zero aNonzero nz2 (by simpa [zeroB] using vanish)
  exact ⟨F,hom,irr,kernel,A,B,aNonzero,bNonzero,residual⟩

end
end SquareFreeQuintic
