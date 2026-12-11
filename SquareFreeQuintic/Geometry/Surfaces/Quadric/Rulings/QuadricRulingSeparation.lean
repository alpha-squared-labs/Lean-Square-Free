/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricFixedRulings
import SquareFreeQuintic.Geometry.Fibres.Centres.Multiplicity.FibreCentreComponent
import Mathlib.Tactic

/-! Distinct coordinate sections of the actual quadric share no ruling line. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

private theorem quadricLeftPairCannotContainLine {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (i j : Fin 5) (apart : i ≠ j)
    (f : (Fin 2 → ℂ) →ₗ[ℂ] V) (inj : Function.Injective f)
    (on : ∀ t, fibreCentreOnProjectedSurface D.a (f t)) (hit : ∀ t, f t i = 0 ∧ f t j = 0) : False := by
  let b := Pi.basisFun ℂ (Fin 2)
  let c := Pi.basisFun ℂ (Fin 5)
  let φ : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval (fun k => ∑ m : Fin 2, C (f (b m) k) * X m)
  have value (t : Fin 2 → ℂ) (P : MvPolynomial (Fin 5) ℂ) :
      aeval t (φ P) = aeval (f t) P := by
    have image : (aeval t).comp φ = aeval (f t) := by
      apply MvPolynomial.algHom_ext
      intro k
      have expand := b.sum_repr t
      simp only [b,Pi.basisFun_repr] at expand
      have atK := congrArg (fun w : Fin 2 → ℂ => f w k) expand
      change aeval t (φ (X k)) = aeval (f t) (X k)
      simpa only [φ,aeval_X,map_sum,map_mul,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,map_smul,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using atK
    exact DFunLike.congr_fun image P
  obtain ⟨g,back⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    aeval (fun m => ∑ k : Fin 5, C (g (c k) m) * X k)
  have onto : Function.Surjective φ := by
    have inverse : φ.comp ψ = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro m
      change φ (ψ (X m)) = X m
      apply MvPolynomial.funext
      intro t
      rw [← aeval_eq_eval,value]
      have expand := c.sum_repr (f t)
      simp only [c,Pi.basisFun_repr] at expand
      have atM := congrArg (fun w : V => g w m) expand
      have result : g (f t) m = t m := congrFun (DFunLike.congr_fun back t) m
      simpa only [ψ,result,aeval_X,map_sum,map_mul,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,map_smul,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using atM
    exact fun P => ⟨ψ P, DFunLike.congr_fun inverse P⟩
  let I := RingHom.ker φ
  let _ : I.IsPrime := RingHom.ker_isPrime _
  have inside : fibreCentreSurfaceIdeal D.a ≤ I := by
    intro P mem
    change φ P = 0
    apply MvPolynomial.funext
    intro t
    rw [← aeval_eq_eval, value,map_zero]
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_eq_zero fun n _ => on t _ n (homogeneousComponent_isHomogeneous n P) ?_
    exact (fibreCentreSurfaceEquation D.a _ (homogeneousComponent_isHomogeneous n P)).mp
      (fibreCentreSurfaceHomogeneous D.a P mem n)
  have xi : X i ∈ I := by
    change φ (X i) = 0
    apply MvPolynomial.funext
    intro t
    rw [← aeval_eq_eval, value,aeval_X,map_zero]
    exact (hit t).1
  have xj : X j ∈ I := by
    change φ (X j) = 0
    apply MvPolynomial.funext
    intro t
    rw [← aeval_eq_eval, value,aeval_X,map_zero]
    exact (hit t).2
  have inclusion : fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j} ≤ I :=
    sup_le inside (Ideal.span_le.mpr (Set.insert_subset xi (Set.singleton_subset_iff.mpr xj)))
  have rank : Algebra.trdeg ℂ (MvPolynomial (Fin 5) ℂ ⧸ I) = 2 := by
    simpa only [I,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_id,Cardinal.lift_natCast,
      Fintype.card_fin,Nat.cast_ofNat] using (Ideal.quotientKerAlgEquivOfSurjective onto).trdeg_eq
  have size : affineDimension I = 2 := by
    exact_mod_cast (hilbert_natDegree_eq_trdeg I _ (coordinateHilbert_eventually I)).trans rank
  have bound := (fibreCentreQuotientDimension inclusion).trans (quadricLeftNoCommonCoordinateCurve D full degree i j apart)
  rw [size] at bound
  omega

private def segreLine (axis : Fin 2) (x : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] W where
  toFun t := if axis = 0 then quadricSegreVector x t else quadricSegreVector t x
  map_add' s t := by
    by_cases h : axis = 0 <;> funext k <;> fin_cases k <;>
      simp [h,quadricSegreVector,Pi.add_apply,mul_add,add_mul]
  map_smul' a t := by
    by_cases h : axis = 0 <;> funext k <;> fin_cases k <;>
      simp [h,quadricSegreVector,Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_assoc]

private theorem segreLineInjective (axis : Fin 2) (x : Fin 2 → ℂ) (live : x ≠ 0) :
    Function.Injective (segreLine axis x) := by
  have choice : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! zero
    exact live (funext (fun j => by fin_cases j; exacts [zero.1,zero.2]))
  intro s t same
  have z (k : Fin 4) := congrFun same k
  fin_cases axis
  · rcases choice with h|h
    · funext j
      fin_cases j
      · exact mul_left_cancel₀ h (z 0)
      · exact mul_left_cancel₀ h (z 1)
    · funext j
      fin_cases j
      · exact mul_left_cancel₀ h (z 2)
      · exact mul_left_cancel₀ h (z 3)
  · rcases choice with h|h
    · funext j
      fin_cases j
      · exact mul_right_cancel₀ h (z 0)
      · exact mul_right_cancel₀ h (z 2)
    · funext j
      fin_cases j
      · exact mul_right_cancel₀ h (z 1)
      · exact mul_right_cancel₀ h (z 3)

/-- Two original coordinate hyperplanes cannot have the same zero in
either ruling of their common split Segre coordinate system. -/
theorem quadricRulingZerosSeparate {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (e : Equiv.Perm (Fin 5))
    (c : V) (live : ∀ i, c i ≠ 0) (relation : ∑ k,c k • D.a k = 0)
    (F : MvPolynomial (Fin 4) ℂ) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ z, Q z = aeval z F) (f : Q.IsometryEquiv quadricSegreForm)
    (A B : Fin 5 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (factor : ∀ i x y, cubicCommonSpaceLift e c (f.symm (quadricSegreVector x y)) i = A i x * B i y)
    (i j : Fin 5) (apart : i ≠ j) (x : Fin 2 → ℂ) (nonzero : x ≠ 0) :
    ¬(A i x = 0 ∧ A j x = 0) ∧ ¬(B i x = 0 ∧ B j x = 0) := by
  let xLift : W →ₗ[ℂ] V := LinearMap.pi (quadricLeftLinearCoordinate e c)
  let g (a : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] V := xLift.comp (f.symm.toLinearEquiv.toLinearMap.comp (segreLine a x))
  have gval (a : Fin 2) (t : Fin 2 → ℂ) : g a t = cubicCommonSpaceLift e c (f.symm (segreLine a x t)) := rfl
  have gproj (a : Fin 2) (t : Fin 2 → ℂ) : g a t ∘ cubicCommonPlaneCoordinates e = f.symm (segreLine a x t) :=
    (congrArg (fun z : V => z ∘ cubicCommonPlaneCoordinates e) (gval a t)).trans (cubicCommonSpaceLiftProjection e c _)
  have inject (a : Fin 2) : Function.Injective (g a) := by
    intro t u eq
    apply segreLineInjective a x nonzero
    apply f.symm.toLinearEquiv.injective
    exact (gproj a t).symm.trans ((congrArg (fun z : V => z ∘ cubicCommonPlaneCoordinates e) eq).trans (gproj a u))
  have on (a : Fin 2) (t : Fin 2 → ℂ) : fibreCentreOnProjectedSurface D.a (g a t) := by
    have lin : ∑ k, c k * g a t k = 0 := by
      rw [gval]
      simpa using cubicCommonSpaceLiftRelation e c (live _) (f.symm (segreLine a x t))
    apply (surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel _ lin).mpr
    rw [gproj,← form,f.symm.map_app,quadricSegreForm_apply]
    fin_cases a <;> simp [segreLine,quadricSegreVector] <;> ring
  constructor
  · rintro ⟨hi,hj⟩
    exact quadricLeftPairCannotContainLine D full degree i j apart (g 0) (inject 0) (on 0) (fun t => by
      rw [gval]
      change cubicCommonSpaceLift e c (f.symm (quadricSegreVector x t)) i = 0 ∧
        cubicCommonSpaceLift e c (f.symm (quadricSegreVector x t)) j = 0
      rw [factor,factor,hi,hj,zero_mul,zero_mul]
      exact ⟨rfl,rfl⟩)
  · rintro ⟨hi,hj⟩
    exact quadricLeftPairCannotContainLine D full degree i j apart (g 1) (inject 1) (on 1) (fun t => by
      rw [gval]
      change cubicCommonSpaceLift e c (f.symm (quadricSegreVector t x)) i = 0 ∧
        cubicCommonSpaceLift e c (f.symm (quadricSegreVector t x)) j = 0
      rw [factor,factor,hi,hj,mul_zero,mul_zero]
      exact ⟨rfl,rfl⟩)

end
end SquareFreeQuintic
