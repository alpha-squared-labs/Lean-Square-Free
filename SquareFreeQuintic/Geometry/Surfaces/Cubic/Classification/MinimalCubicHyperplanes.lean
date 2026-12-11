/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicRulings
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicRulings
import Mathlib.Tactic

/-! The hyperplanes containing two different lines of the cubic have a common point. -/

@[expose] public section
namespace SquareFreeQuintic
open Module Submodule MvPolynomial Matrix
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A₅" => MvPolynomial (Fin 5) ℂ
private abbrev e₀ : V := ![1,0,0,0,0]
private abbrev e₁ : V := ![0,1,0,0,0]
private abbrev e₄ : V := ![0,0,0,0,1]
private def ruling (r : Option ℂ) := plane (scrollBase r) (scrollFibre r)

private theorem scrollAlternatives {W : Submodule ℂ V} (rank : finrank ℂ W=2)
    (onS : ∀ z∈W,z 2*z 4=z 3^2 ∧ z 2*z 1=z 3*z 0 ∧ z 0*z 4=z 1*z 3) :
    W=directrix ∨ ∃ r,W=ruling r := by
  rcases minimalCubicScrollLines W rank onS with h|h|⟨r,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨none,h⟩
  · exact Or.inr ⟨some r,h⟩

private theorem twoRulings (f : V →ₗ[ℂ] ℂ) (r s : Option ℂ) (diff : r≠s)
    (hr : f (scrollBase r)=0) (hs : f (scrollBase s)=0) : f e₀=0 := by
  have val (t : ℂ) : f (scrollBase (some t))=f e₀+t*f e₁ := by
    have rep : scrollBase (some t)=e₀+t • e₁ := by
      funext i; fin_cases i <;> simp [scrollBase,e₀,e₁,smul_eq_mul]
    rw [rep,map_add,map_smul,smul_eq_mul]
  cases r with
  | none =>
    change f e₁=0 at hr
    cases s with
    | none => exact (diff rfl).elim
    | some s => simpa only [val,hr,mul_zero,add_zero] using hs
  | some r =>
    rw [val] at hr
    cases s with
    | none => change f e₁=0 at hs; simpa only [hs,mul_zero,add_zero] using hr
    | some s =>
      rw [val] at hs
      have nr : r-s≠0 := sub_ne_zero.mpr (fun h => diff (congrArg some h))
      have z : (r-s)*f e₁=0 := by linear_combination hr-hs
      rw [(mul_eq_zero.mp z).resolve_left nr,mul_zero,add_zero] at hr
      exact hr

private theorem scrollPoint (f : V →ₗ[ℂ] ℂ) (U W : Submodule ℂ V) (diff : U≠W)
    (hu : U=directrix ∨ ∃ r,U=ruling r) (hw : W=directrix ∨ ∃ r,W=ruling r)
    (ku : U≤f.ker) (kw : W≤f.ker) : f e₀=0 := by
  have direct : e₀∈directrix := subset_span (by simp)
  rcases hu with rfl|⟨r,rfl⟩
  · exact ku direct
  rcases hw with rfl|⟨s,rfl⟩
  · exact kw direct
  exact twoRulings f r s (fun h => diff (congrArg ruling h))
    (ku (subset_span (by simp))) (kw (subset_span (by simp)))

private theorem quadraticAtRing {K R : Type} [Field K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
    (x : Fin 5 → K) (z : Fin 5 → R)
    (onS : ∀ (F : A₅) (n : ℕ), F.IsHomogeneous n → aeval x F=0 → aeval z F=0)
    (M : Matrix (Fin 5) (Fin 5) ℂ) (i j k l : Fin 5)
    (eqn : let y := (M.map (algebraMap ℂ K)).mulVec x; y i*y j=y k*y l) :
    let y := (M.map (algebraMap ℂ R)).mulVec z
    y i*y j=y k*y l := by
  let L (a : Fin 5) : A₅ := ∑ b,C (M a b)*X b
  have lin (a) : (L a).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun b _ => (isHomogeneous_X ..).C_mul (M a b)
  let Q := L i*L j-L k*L l
  have deg : Q.IsHomogeneous 2 := ((lin i).mul (lin j)).sub ((lin k).mul (lin l))
  have van : aeval x Q=0 := by
    simpa only [Q,L,map_sub,map_mul,map_sum,aeval_X,aeval_C,sub_eq_zero,Matrix.mulVec,
      dotProduct,Matrix.map_apply] using eqn
  simpa only [Q,L,map_sub,map_mul,map_sum,aeval_X,aeval_C,sub_eq_zero,Matrix.mulVec,
    dotProduct,Matrix.map_apply] using onS Q 2 deg van

private theorem quadraticAt {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (z : V)
    (onS : fibreCentreOnProjectedSurface x z) (M : Matrix (Fin 5) (Fin 5) ℂ) (i j k l : Fin 5)
    (eqn : let y := (M.map (algebraMap ℂ K)).mulVec x; y i*y j=y k*y l) :
    let y := M.mulVec z
    y i*y j=y k*y l := by
  simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using quadraticAtRing x z onS M i j k l eqn

/-- On a nondegenerate integral cubic surface there is a projective point common
to every hyperplane containing two distinct lines on the surface. On the scroll
one can choose a point of the directrix; on the cone one takes the vertex. -/
theorem minimalCubicTwoLineHyperplanes {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K)
    (chart : minimalCubicChart x) :
    ∃ p : V,p≠0 ∧ ∀ (f : V →ₗ[ℂ] ℂ) (U W : Submodule ℂ V),U≠W →
      finrank ℂ U=2 → finrank ℂ W=2 →
      (∀ z∈U,fibreCentreOnProjectedSurface x z) → (∀ z∈W,fibreCentreOnProjectedSurface x z) →
      U≤f.ker → W≤f.ker → f p=0 := by
  obtain ⟨M,det,t,u,z,_,model⟩ := chart
  have unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det)
  let E := LinearEquiv.ofBijective M.mulVecLin ⟨mulVec_injective_iff_isUnit.mpr unit,mulVec_surjective_iff_isUnit.mpr unit⟩
  let T (W : Submodule ℂ V) := W.map E.toLinearMap
  have rk (W) : finrank ℂ (T W)=finrank ℂ W := (W.equivMapOfInjective E.toLinearMap E.injective).finrank_eq.symm
  have back (W) (w) (hw : w∈T W) : E.symm w∈W := by obtain ⟨v,hv,rfl⟩ := hw; simpa using hv
  have away (v : V) (nz : v≠0) : E.symm v≠0 := fun h => nz (E.symm.injective (h.trans (map_zero _).symm))
  rcases model with scroll|cone
  · refine ⟨E.symm e₀,away _ (fun h => by simpa [e₀] using congrFun h 0),?_⟩
    have values : (M.map (algebraMap ℂ K)).mulVec x=(fun i => z*![1,t,u,u*t,u*t^2] i) := scroll
    intro f U W diff du dw hu hw ku kw
    let g := f.comp E.symm.toLinearMap
    have classify (W : Submodule ℂ V) (dim : finrank ℂ W=2) (lies : ∀ w∈W,fibreCentreOnProjectedSurface x w) :
        T W=directrix ∨ ∃ r,T W=ruling r := by
      apply scrollAlternatives ((rk W).trans dim)
      rintro w ⟨v,hv,rfl⟩
      change (M.mulVec v) 2*(M.mulVec v) 4=_ ∧ _ ∧ _
      simp only [sq]
      refine ⟨quadraticAt x v (lies v hv) M 2 4 3 3 ?_,quadraticAt x v (lies v hv) M 2 1 3 0 ?_,
        quadraticAt x v (lies v hv) M 0 4 1 3 ?_⟩ <;>
        dsimp only <;> rw [values] <;> dsimp <;> ring
    apply scrollPoint g (T U) (T W) (fun h => diff ((Submodule.map_injective_of_injective E.injective) h))
      (classify U du hu) (classify W dw hw)
    · exact fun w hw => ku (back U w hw)
    · exact fun w hw => kw (back W w hw)
  · refine ⟨E.symm e₄,away _ (fun h => by simpa [e₄] using congrFun h 4),?_⟩
    have values : (M.map (algebraMap ℂ K)).mulVec x=(fun i => z*![1,t,t^2,t^3,u] i) := cone
    intro f U W _ du _ hu _ ku _
    have hit : e₄∈T U := by
      apply minimalCubicConeLines _ ((rk U).trans du)
      rintro w ⟨v,hv,rfl⟩
      simp only [sq]
      refine ⟨quadraticAt x v (hu v hv) M 0 2 1 1 ?_,quadraticAt x v (hu v hv) M 0 3 1 2 ?_,
        quadraticAt x v (hu v hv) M 1 3 2 2 ?_⟩ <;>
        dsimp only <;> rw [values] <;> dsimp <;> ring
    exact ku (back U e₄ hit)

end
end SquareFreeQuintic
