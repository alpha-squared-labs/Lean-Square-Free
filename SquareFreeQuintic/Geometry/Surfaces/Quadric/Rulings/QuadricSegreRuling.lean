/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

/-! The two families of lines of a smooth four-coordinate quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Module
noncomputable section

local notation "W" => Fin 4 → ℂ

/-- The equation of the rank-one matrices in four homogeneous coordinates. -/
def quadricSegreForm : QuadraticForm ℂ W := QuadraticMap.proj 0 3 - QuadraticMap.proj 1 2

theorem quadricSegreForm_apply (z : W) : quadricSegreForm z = z 0 * z 3 - z 1 * z 2 := rfl

private theorem segrePolar (w z : W) : quadricSegreForm.polarBilin w z =
    w 0*z 3+w 3*z 0-w 1*z 2-w 2*z 1 := by
  simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,quadricSegreForm_apply,Pi.add_apply]
  ring

private theorem segrePolarNondegenerate : quadricSegreForm.polarBilin.Nondegenerate := by
  have symm : quadricSegreForm.polarBilin.IsSymm :=
    ⟨fun w z => QuadraticMap.polar_comm _ w z⟩
  apply symm.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro w h
  have a := h (Pi.single 3 1)
  have b := h (Pi.single 2 1)
  have c := h (Pi.single 1 1)
  have d := h (Pi.single 0 1)
  rw [segrePolar] at a b c d
  norm_num [Pi.single_apply] at a b c d
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

/-- One linear coordinate change identifies a nondegenerate complex quadric
with the rank-one (2\times2) matrices. -/
theorem quadricSegreIsometry (Q : QuadraticForm ℂ W) (nd : Q.polarBilin.Nondegenerate) :
    Nonempty (Q.IsometryEquiv quadricSegreForm) := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have associatedSeparating (F : QuadraticForm ℂ W) (hF : F.polarBilin.Nondegenerate) :
      F.associated.SeparatingLeft := by
    intro z zero
    apply hF.1 z
    intro w
    rw [QuadraticMap.isOrtho_polarBilin, ← QuadraticMap.associated_isOrtho]
    exact zero w
  exact QuadraticForm.equivalent_of_isAlgClosed Q quadricSegreForm
    (associatedSeparating Q nd) (associatedSeparating quadricSegreForm segrePolarNondegenerate)

/-- Coordinates of the outer product of two binary vectors. -/
def quadricSegreVector {R : Type*} [Mul R] (x y : Fin 2 → R) : Fin 4 → R :=
  ![x 0*y 0, x 0*y 1, x 1*y 0, x 1*y 1]

private theorem segreOuterProduct {K : Type*} [Field K] (w : Fin 4 → K) (live : w ≠ 0)
    (det : w 0*w 3 = w 1*w 2) :
    ∃ x y : Fin 2 → K, x ≠ 0 ∧ y ≠ 0 ∧ w = quadricSegreVector x y := by
  have liveFactors (x y : Fin 2 → K) (h : w = quadricSegreVector x y) : x ≠ 0 ∧ y ≠ 0 := by
    constructor <;> intro zero <;> apply live <;> rw [h,zero] <;>
      funext i <;> fin_cases i <;> simp [quadricSegreVector]
  suffices result : ∃ x y, w = quadricSegreVector x y by
    obtain ⟨x,y,h⟩ := result
    exact ⟨x,y,(liveFactors x y h).1,(liveFactors x y h).2,h⟩
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · refine ⟨![0,1],![w 2,w 3],?_⟩
      funext i
      fin_cases i <;> simp [quadricSegreVector,h0,h1]
    · have h2 : w 2 = 0 := (mul_eq_zero.mp (by simpa [h0] using det.symm)).resolve_left h1
      refine ⟨![w 1,w 3],![0,1],?_⟩
      funext i
      fin_cases i <;> simp [quadricSegreVector,h0,h2]
  · refine ⟨![w 0,w 2],![1,w 1/w 0],?_⟩
    funext i
    fin_cases i
    · simp [quadricSegreVector]
    · exact (mul_div_cancel₀ _ h0).symm
    · simp [quadricSegreVector]
    · change w 3 = w 2*(w 1/w 0)
      rw [← mul_div_assoc]
      apply (eq_div_iff h0).mpr
      simpa only [mul_comm] using det

private def rulingLinearForm (u : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  u 1 • LinearMap.proj 0 - u 0 • LinearMap.proj 1

private theorem rulingLinearForm_apply (u x : Fin 2 → ℂ) :
    rulingLinearForm u x = u 1*x 0-u 0*x 1 := rfl

private theorem rulingLinearForm_ne_zero (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    rulingLinearForm u ≠ 0 := by
  intro zero
  have evalZero (x : Fin 2 → ℂ) : u 1*x 0-u 0*x 1 = 0 := by
    rw [← rulingLinearForm_apply,zero,LinearMap.zero_apply]
  apply hu
  funext i
  fin_cases i
  · simpa using evalZero ![0,1]
  · simpa using evalZero ![1,0]

private theorem segreHyperplaneFactors (ℓ : W →ₗ[ℂ] ℂ) (live : ℓ ≠ 0) (u v : W)
    (ind : LinearIndependent ℂ (![u,v] : Fin 2 → W))
    (on : ∀ s t : ℂ, quadricSegreForm (s • u+t • v) = 0) (hu : ℓ u = 0) (hv : ℓ v = 0) :
    ∃ a b : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x y, ℓ (quadricSegreVector x y) = a x*b y := by
  let B : LinearMap.BilinForm ℂ W := quadricSegreForm.polarBilin
  have nondeg : B.Nondegenerate := segrePolarNondegenerate
  let S := Submodule.span ℂ (Set.range (![u,v] : Fin 2 → W))
  have pair : Set.range (![u,v] : Fin 2 → W) = {u,v} := Matrix.range_cons_cons_empty _ _ _
  have all (x : W) (hx : x ∈ S) : quadricSegreForm x = 0 ∧ ℓ x = 0 := by
    change x ∈ Submodule.span ℂ (Set.range (![u,v] : Fin 2 → W)) at hx
    rw [pair] at hx
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨on s t,by simp [hu,hv]⟩
  have symmetric : B.IsSymm := ⟨fun x y => QuadraticMap.polar_comm _ x y⟩
  have inside : S ≤ B.orthogonal S := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change quadricSegreForm.polarBilin y x = 0
    rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,
      (all _ (S.add_mem hy hx)).1,(all _ hy).1,(all _ hx).1,sub_zero,sub_zero]
  have dimension : finrank ℂ S = 2 := by
    rw [finrank_span_eq_card ind,Fintype.card_fin]
  have other := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) S
  rw [dimension,nondeg.ker_eq_bot,inf_bot_eq,finrank_bot,add_zero,Module.finrank_fin_fun] at other
  have own : B.orthogonal S = S := (Submodule.eq_of_le_of_finrank_eq inside (by omega)).symm
  obtain ⟨w,hw⟩ := (B.toDual nondeg).surjective ℓ
  have eqn (z : W) : B w z = ℓ z := by
    rw [← hw,LinearMap.BilinForm.toDual_def]
  have mem : w ∈ S := by
    rw [← own]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun z hz => by rw [symmetric.eq z w,eqn,(all z hz).2])
  have nz : w ≠ 0 := by
    intro zero
    apply live
    apply LinearMap.ext
    intro z
    rw [← eqn,zero,map_zero,LinearMap.zero_apply]
  have det : w 0*w 3 = w 1*w 2 := sub_eq_zero.mp ((quadricSegreForm_apply w).symm.trans (all w mem).1)
  obtain ⟨p,q,hp,hq,form⟩ := segreOuterProduct w nz det
  refine ⟨rulingLinearForm p,rulingLinearForm q,rulingLinearForm_ne_zero p hp,rulingLinearForm_ne_zero q hq,
    fun x y => ?_⟩
  rw [← eqn,show B = quadricSegreForm.polarBilin from rfl,segrePolar,form]
  simp [quadricSegreVector,rulingLinearForm_apply]
  ring

/-- A hyperplane containing a line on a smooth quadric cuts a product of one
linear form in each ruling, in the coordinates of any chosen Segre isometry. -/
theorem quadricSegreSectionFactors (Q : QuadraticForm ℂ W) (f : Q.IsometryEquiv quadricSegreForm)
    (ℓ : W →ₗ[ℂ] ℂ) (live : ℓ ≠ 0) (u v : W)
    (ind : LinearIndependent ℂ (![u,v] : Fin 2 → W))
    (on : ∀ s t : ℂ, Q (s • u+t • v) = 0) (hu : ℓ u = 0) (hv : ℓ v = 0) :
    ∃ a b : (Fin 2 → ℂ) →ₗ[ℂ] ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x y, ℓ (f.symm (quadricSegreVector x y)) = a x*b y := by
  let e := f.toLinearEquiv
  have nz : ℓ.comp e.symm.toLinearMap ≠ 0 := by
    intro zero
    apply live
    apply LinearMap.ext
    intro w
    have eq := DFunLike.congr_fun zero (e w)
    simpa using eq
  have ind' : LinearIndependent ℂ (![e u,e v] : Fin 2 → W) := by
    have vector : (![e u,e v] : Fin 2 → W) = e.toLinearMap ∘ ![u,v] := by
      funext i
      fin_cases i <;> rfl
    rw [vector]
    exact ind.map' _ (LinearMap.ker_eq_bot.mpr e.injective)
  have on' (s t : ℂ) : quadricSegreForm (s • e u + t • e v) = 0 := by
    rw [← e.map_smul, ← e.map_smul, ← e.map_add]
    exact (f.map_app' (s • u + t • v)).trans (on s t)
  exact segreHyperplaneFactors (ℓ.comp e.symm.toLinearMap) nz (e u) (e v) ind' on'
    (by simpa using hu) (by simpa using hv)

end
end SquareFreeQuintic
