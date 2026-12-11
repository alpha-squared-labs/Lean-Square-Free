/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonChart
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicDualTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicConeTangent
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicConjugateCurve
import Mathlib.Tactic

/-! Semilinear transport of the tangent test on the spanning hyperplane. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial TrivSqZeroExt
noncomputable section

local notation "P₅" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

private def dualConjugate (σ : ℂ ≃+* ℂ) : B ≃+* B where
  toFun b := ⟨σ b.fst,σ b.snd⟩
  invFun b := ⟨σ.symm b.fst,σ.symm b.snd⟩
  left_inv b := TrivSqZeroExt.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _)
  right_inv b := TrivSqZeroExt.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)
  map_add' a b := TrivSqZeroExt.ext (σ.map_add _ _) (σ.map_add _ _)
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact σ.map_mul _ _
    · let a' : B := ⟨σ a.fst,σ a.snd⟩
      let b' : B := ⟨σ b.fst,σ b.snd⟩
      change σ (TrivSqZeroExt.snd (a*b : B)) = TrivSqZeroExt.snd (a'*b' : B)
      rw [DualNumber.snd_mul,DualNumber.snd_mul,map_add,map_mul,map_mul]; rfl

private theorem dualLinearSum (c : V) (f : Fin 5 → Fin 5) (p v : V) :
    (∑ k,algebraMap ℂ B (c k)*cubicDualPoint p v (f k)) =
      (⟨∑ k,c k*p (f k), ∑ k,c k*v (f k)⟩ : B) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    change (∑ k,(algebraMap ℂ B (c k)*cubicDualPoint p v (f k)).fst) = ∑ k,c k*p (f k)
    apply sum_congr rfl
    intro k _
    rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.algebraMap_eq_inl]; rfl
  · rw [TrivSqZeroExt.snd_sum]
    change (∑ k,(algebraMap ℂ B (c k)*cubicDualPoint p v (f k)).snd) = ∑ k,c k*v (f k)
    apply sum_congr rfl
    intro k _
    rw [DualNumber.snd_mul,TrivSqZeroExt.algebraMap_eq_inl]
    change c k*v (f k)+0*p (f k) = _
    rw [zero_mul,add_zero]

set_option maxHeartbeats 1200000 in
/-- If the tangent contains the entire spanning hyperplane, the semilinear
permutation of the actual image preserves this property. -/
theorem cubicCommonTangentTransport (D : Branch K) (c : V) (relation : ∑ k,c k • D.a k = 0)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t,τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t))
    (action : ∀ k,τ (D.a k) = D.a (π k)/D.a (π 0))
    (p : V) (onP : fibreCentreOnProjectedSurface D.a p)
    (allTangent : ∀ v : V, (∑ k,c k*v k = 0) → v ∈ cubicAffineTangent D.a p) :
    let q : V := fun j => σ (p (π.symm j))
    fibreCentreOnProjectedSurface D.a q ∧
      ∀ u : V, (∑ k,c k*u k = 0) → u ∈ cubicAffineTangent D.a q := by
  let q : V := fun j => σ (p (π.symm j))
  let S := movePolynomial σ π
  let I := fibreCentreSurfaceIdeal D.a
  have onQ : fibreCentreOnProjectedSurface D.a q := (moveSurfacePoint D σ τ π coeff action p).mpr onP
  have stable : I.map S.toRingHom = I := surfaceStable D.a σ τ π coeff (D.unitCoords _).1 action
  have mem (F : P₅) : S F ∈ I ↔ F ∈ I := by
    conv_lhs => rw [←stable]
    rw [Ideal.mem_map_iff_of_surjective S.toRingHom S.surjective]
    simp
  have generic (G : P₅) (n : ℕ) (hom : G.IsHomogeneous n) (homS : (S G).IsHomogeneous n) :
      aeval D.a (S G) = 0 ↔ aeval D.a G = 0 :=
    (fibreCentreSurfaceEquation _ _ homS).symm.trans ((mem G).trans (fibreCentreSurfaceEquation _ _ hom))
  refine ⟨onQ,fun u linearU => ?_⟩
  let L : P₅ := ∑ k,C (c k)*X k
  have Lhom : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun k _ => isHomogeneous_C_mul_X (c k) k)
  have Lvan : aeval D.a L = 0 := by
    simpa only [L,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def] using relation
  have SLhom : (S L).IsHomogeneous 1 := (Lhom.map σ.toRingHom).rename_isHomogeneous
  have SLformula : S L = ∑ k,C (σ (c k))*X (π k) := by simp [S,L,movePolynomial]
  have Ldual := (cubicAffineTangent_iff_dual D.a p u onP).mp (allTangent u linearU)
    (S L) 1 SLhom ((generic L 1 Lhom SLhom).mpr Lvan)
  have sumU : ∑ k,σ (c k)*u (π k) = 0 := by
    rw [SLformula,map_sum] at Ldual
    simp only [map_mul,aeval_C,aeval_X,dualLinearSum] at Ldual
    exact congrArg (fun b : B => b.snd) Ldual
  let v : V := fun k => σ.symm (u (π k))
  have linearV : ∑ k,c k*v k = 0 := by
    apply σ.injective
    simpa only [map_zero,map_sum,map_mul,v,RingEquiv.apply_symm_apply] using sumU
  apply (cubicAffineTangent_iff_dual D.a q u onQ).mpr
  intro F n hom vanish
  obtain ⟨G,rfl⟩ := S.surjective F
  have hG : G.IsHomogeneous n := by
    rw [← S.symm_apply_apply G]
    exact hom.rename_isHomogeneous.map σ.symm.toRingHom
  have dualV := (cubicAffineTangent_iff_dual D.a p v onP).mp (allTangent v linearV)
    G n hG ((generic G n hG hom).mp vanish)
  have dualAction (j : Fin 5) : dualConjugate σ (cubicDualPoint p v j) = cubicDualPoint q u (π j) := by
    apply TrivSqZeroExt.ext
    · change σ (p j) = σ (p (π.symm (π j)))
      rw [Equiv.symm_apply_apply]
    · exact σ.apply_symm_apply _
  have dualCoeff (t : ℂ) : dualConjugate σ (algebraMap ℂ B t) = algebraMap ℂ B (σ t) := by
    rw [TrivSqZeroExt.algebraMap_eq_inl]
    apply TrivSqZeroExt.ext
    · rfl
    · exact σ.map_zero
  rw [show aeval (cubicDualPoint q u) (S G) = dualConjugate σ (aeval (cubicDualPoint p v) G) from
    moveEvaluation σ (dualConjugate σ) π (cubicDualPoint p v) (cubicDualPoint q u) dualCoeff dualAction G,
    dualV,map_zero]

/-- On the hyperplane, the tangent test is the fixed cubic equation
evaluated over the dual numbers. -/
theorem cubicCommonTangentEquation (D : Branch K) (e : Equiv.Perm (Fin 5)) (c : V)
    (live : c (e 3) ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (F : MvPolynomial (Fin 4) ℂ) (hom : F.IsHomogeneous 3)
    (kernel : ∀ P : MvPolynomial (Fin 4) ℂ,
      fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) P = 0 ↔ F ∣ P)
    (p v : V) (onP : fibreCentreOnProjectedSurface D.a p)
    (linearP : ∑ k,c k*p k = 0) (linearV : ∑ k,c k*v k = 0) :
    v ∈ cubicAffineTangent D.a p ↔
      aeval (cubicDualPoint p v ∘ cubicCommonPlaneCoordinates e) F = 0 := by
  rw [cubicAffineTangent_iff_dual D.a p v onP]
  apply cubicCommonSpaceEquation D e c live relation F hom kernel
  have equality := dualLinearSum c id p v
  simp only [id_eq,linearP,linearV] at equality
  exact equality

end
end SquareFreeQuintic
