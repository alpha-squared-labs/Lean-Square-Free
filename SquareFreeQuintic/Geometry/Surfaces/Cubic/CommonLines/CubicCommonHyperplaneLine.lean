/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.CommonLines.CubicCommonSection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicCoordinateSection
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicConjugateCurve
import SquareFreeQuintic.Geometry.Fibres.Centres.Charts.FibreCentreLinearCoordinates
import Mathlib.Tactic

/-! A common coordinate curve in the actual three-space fills
the line cut out by the two coordinate hyperplanes. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Matrix MvPolynomial OAI.QuarticPowerFree
noncomputable section

local notation "P₅" => MvPolynomial (Fin 5) ℂ
local notation "M₅" => Matrix (Fin 5) (Fin 5) ℂ

variable {K : Type} [Field K] [Algebra ℂ K]

set_option maxHeartbeats 1000000 in
/-- The entire line in the actual spanning hyperplane belongs to the
left image when the common coordinate section contains a curve. -/
theorem cubicCommonPairContainsHyperplaneLine (D : Branch K)
    (c : Fin 5 → ℂ) (live : ∀ i, c i ≠ 0) (relation : ∑ i, c i • D.a i = 0)
    (i j : Fin 5) (apart : i ≠ j)
    (curve : 1 < affineDimension (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}))
    (w : Fin 5 → ℂ) (wi : w i = 0) (wj : w j = 0) (onHyperplane : ∑ k, c k*w k = 0) :
    fibreCentreOnProjectedSurface D.a w := by
  classical
  let J := fibreCentreSurfaceIdeal D.a
  let N := J ⊔ Ideal.span ({X i,X j} : Set P₅)
  let L := fibreCentreLinearEquation c
  have lj : L ∈ J := by
    apply (fibreCentreSurfaceEquation _ _ (fibreCentreLinearEquationHom c)).mpr
    simpa only [L,fibreCentreLinearEquation,map_sum,map_mul,aeval_C,aeval_X,Algebra.smul_def]
      using relation
  obtain ⟨r,_,off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card from by simp [apart])
  have ri : r ≠ i := fun eq => off (by simp [eq])
  have rj : r ≠ j := fun eq => off (by simp [eq])
  let F := (1 : M₅).updateRow r c
  have rows : ∑ k,c k • (1 : M₅) k = c := by
    ext k
    simp [Matrix.one_apply,Finset.sum_apply]
  have det : F.det = c r := by
    have d := Matrix.det_updateRow_sum (1 : M₅) r c
    rw [rows,Matrix.det_one,smul_eq_mul,mul_one] at d
    exact d
  have inv : IsUnit F.det := isUnit_iff_ne_zero.mpr (det ▸ live r)
  let E := fibreCentreLinearCoordinates F inv
  let H := N.map E.symm.toRingEquiv.toRingHom
  have back : H.map E.toRingEquiv.toRingHom = N := by
    change (N.map _).map _ = N
    rw [Ideal.map_map,show E.toRingEquiv.toRingHom.comp E.symm.toRingEquiv.toRingHom = RingHom.id P₅
      from RingHom.ext E.apply_symm_apply,Ideal.map_id]
  have dim : 1 < affineDimension H := by
    have same := congrArg Polynomial.natDegree (fibreCentreLinearHilbert F inv H).2
    change affineDimension H = affineDimension (H.map E.toRingEquiv.toRingHom) at same
    rw [back] at same
    exact same.symm ▸ curve
  have row (k : Fin 5) (kr : k ≠ r) : F k = (1 : M₅) k := by
    simp [F,Matrix.updateRow_ne kr]
  have atX (k : Fin 5) : E (X k) = fibreCentreLinearEquation (F k) := aeval_X ..
  have atFixed (k : Fin 5) (kr : k ≠ r) : E (X k) = X k := by
    rw [atX,row k kr]
    simp [fibreCentreLinearEquation,Matrix.one_apply]
  have bring (P : P₅) (hp : E P ∈ N) : P ∈ H := by
    have hm := Ideal.mem_map_of_mem E.symm.toRingEquiv.toRingHom hp
    change E.symm (E P) ∈ H at hm
    rwa [E.symm_apply_apply] at hm
  have atI : X i ∈ H := bring _ (by
    rw [atFixed i ri.symm]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have atJ : X j ∈ H := bring _ (by
    rw [atFixed j rj.symm]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))
  have atR : X r ∈ H := bring _ (by
    rw [atX,show F r = c by simp [F]]
    exact Ideal.mem_sup_left lj)
  let U := (univ : Finset (Fin 5)) \ {i,j,r}
  have card : U.card = 2 := by
    rw [show U = univ \ {i,j,r} from rfl, card_sdiff_of_subset (subset_univ _)]
    simp [apart,ri.symm,rj.symm]
  obtain ⟨V,rangeV⟩ := enumerateAxes U card
  have omitted (k : Fin 5) (outside : k ∉ Set.range V) : k = i ∨ k = j ∨ k = r := by
    have notMem := (rangeV k).not.mp outside
    simp [U] at notMem
    tauto
  have outside (k : Fin 5) (off : k ∉ Set.range V) : X k ∈ H := by
    rcases omitted k off with rfl|rfl|rfl
    · exact atI
    · exact atJ
    · exact atR
  let H₂ := H.comap (rename V).toRingHom
  have dim₂ : 1 < affineDimension H₂ := by
    have same := congrArg Polynomial.natDegree (minimalCubicCoordinateHilbert H V outside)
    change affineDimension H₂ = affineDimension H at same
    exact same.symm ▸ dim
  have bottom : H₂ = ⊥ := by
    by_contra hn
    have smaller := affineDimension_lt_of_lt (h := 1) ⊥ H₂
      (bot_lt_iff_ne_bot.mpr hn) (bottomDim 2)
    omega
  let v := F *ᵥ w
  have coord (k : Fin 5) (kr : k ≠ r) : v k = w k := by
    change dotProduct (F k) w = w k
    rw [row k kr]
    simp [dotProduct,Matrix.one_apply]
  have zeros (k : Fin 5) (away : k ∉ Set.range V) : v k = 0 := by
    rcases omitted k away with eq|eq|eq
    · rw [eq,coord i ri.symm,wi]
    · rw [eq,coord j rj.symm,wj]
    · rw [eq]
      change dotProduct (F r) w = 0
      simpa [F,dotProduct] using onHyperplane
  intro P n hom van
  have hp : P ∈ J := (fibreCentreSurfaceEquation _ _ hom).mpr van
  have moved : E.symm P ∈ H :=
    Ideal.mem_map_of_mem E.symm.toRingEquiv.toRingHom (Ideal.mem_sup_left hp)
  have zero : killCompl V.injective (E.symm P) = 0 := by
    apply Ideal.mem_bot.mp
    rw [←bottom]
    exact (restrictMem H V outside _).mpr moved
  have value := axisValue V v zeros (E.symm P)
  rw [zero,map_zero] at value
  change aeval w P = 0
  rw [←E.apply_symm_apply P,aeval_eq_eval]
  change eval w (fibreCentreLinearPull F (E.symm P)) = 0
  rw [fibreCentreLinearPullEval,←aeval_eq_eval]
  exact value.symm

/-- Every pair in the five-cycle of a common coordinate section
also has a common curve, with the same filtered Hilbert polynomial. -/
theorem cubicCommonPairConjugate (D : Branch K)
    (σ : ℂ ≃+* ℂ) (τ : K ≃+* K) (π : Equiv.Perm (Fin 5))
    (coeff : ∀ t, τ (algebraMap ℂ K t) = algebraMap ℂ K (σ t))
    (coords : ∀ i, τ (D.a i) = D.a (π i)/D.a (π 0)) (i j : Fin 5) :
    coordinateHilbert (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X (π i),X (π j)}) =
      coordinateHilbert (fibreCentreSurfaceIdeal D.a ⊔ Ideal.span {X i,X j}) := by
  let J := fibreCentreSurfaceIdeal D.a
  let φ := ((MvPolynomial.mapEquiv (Fin 5) σ).trans (renameEquiv ℂ π).toRingEquiv).toRingHom
  have x (k : Fin 5) : φ (X k) = X (π k) := by simp [φ]
  have eq : minimalCubicConjugateIdeal σ π (J ⊔ Ideal.span {X i,X j}) =
      J ⊔ Ideal.span {X (π i),X (π j)} := by
    change Ideal.map φ (J ⊔ Ideal.span {X i,X j}) = _
    rw [Ideal.map_sup,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,x,x]
    rw [show Ideal.map φ J = J from surfaceStable D.a σ τ π coeff (D.unitCoords (π 0)).1 coords]
  rw [←eq]
  exact minimalCubicConjugateHilbert σ π _

end
end SquareFreeQuintic
