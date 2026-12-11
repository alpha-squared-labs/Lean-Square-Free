/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicDualTangent
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicFiniteCharts
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicFiniteCharts
import Mathlib.Tactic

/-! The tangent dimension on a unit chart of the actual cubic image. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix TrivSqZeroExt
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "B" => DualNumber ℂ
variable {K : Type} [Field K] [Algebra ℂ K]

private def chartTangentProjection {x : Fin 5 → K} (frame : CubicModelFrame x)
    (p : V) (I : Fin 3 → Fin 5) : cubicAffineTangent x p →ₗ[ℂ] (Fin 3 → ℂ) :=
  ((LinearMap.pi fun i => (LinearMap.proj (I i) : V →ₗ[ℂ] ℂ)).comp frame.matrix.mulVecLin).domRestrict _

private theorem tangentCoordinates {x : Fin 5 → K} (frame : CubicModelFrame x)
    (p : V) (hp : fibreCentreOnProjectedSurface x p) (flip second : Bool) (valid : second=true → frame.cone=false)
    (live : (frame.matrix.mulVec p) (cubicModelChartIndices frame.cone flip second 0)≠0) :
    Function.Bijective (chartTangentProjection frame p (cubicModelChartIndices frame.cone flip second)) := by
  let I := cubicModelChartIndices frame.cone flip second
  let f := chartTangentProjection frame p I
  let P := frame.matrix.mulVec p
  let E := cubicModelChartEquiv (R := B) frame.cone flip second valid
  have unit (v : V) : IsUnit ((cubicDualPoint P v) (I 0)) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr live.isUnit
  have proj (v : cubicAffineTangent x p) (i : Fin 3) : f v i=(frame.matrix.mulVec v.val) (I i) := rfl
  let lift (v : cubicAffineTangent x p) : {z : Fin 5 → B //
      cubicModelEquations frame.cone z ∧ IsUnit (z (I 0))} :=
    ⟨cubicDualPoint P (frame.matrix.mulVec v.val),cubicTangentModelEquations frame p v.val hp v.property,unit _⟩
  constructor
  · intro v w same
    have mapped : E (lift v)=E (lift w) := by
      apply Subtype.ext
      funext i
      apply TrivSqZeroExt.ext
      · rfl
      · exact (proj v i).symm.trans ((congrFun same i).trans (proj w i))
    have eq := congrArg Subtype.val (E.injective mapped)
    have mat : frame.matrix.mulVec v.val=frame.matrix.mulVec w.val :=
      funext fun i => congrArg (fun a : B => a.snd) (congrFun eq i)
    exact Subtype.ext (Matrix.mulVec_injective_of_det_ne_zero frame.det_ne mat)
  · intro w
    let u : Fin 3 → B := fun j => ⟨P (I j),w j⟩
    have liveU : IsUnit (u 0) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr live.isUnit
    let y := E.symm ⟨u,liveU⟩
    have sel : y.val ∘ I=u := congrArg Subtype.val (E.apply_symm_apply ⟨u,liveU⟩)
    let a := if flip then cubicModelChartBase u liveU else 1
    let b := if flip then 1 else cubicModelChartBase u liveU
    let s := if second then u 2 else u 0
    let t := if second then u 0 else u 2
    have param : cubicModelPoint frame.cone a b s t=y.val := rfl
    let y₀ : V := fun i => (y.val i).fst
    let y₁ : V := fun i => (y.val i).snd
    have eqY : cubicModelEquations frame.cone y₀ := by
      let g : B →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ
      have eq : y₀=cubicModelPoint frame.cone (g a) (g b) (g s) (g t) := by
        change g ∘ y.val=_
        rw [←param,mapPoint]
      rw [eq]
      exact cubicModelPoint_equations ..
    have same : y₀ ∘ I=P ∘ I := funext fun j => congrArg (fun a : B => a.fst) (congrFun sel j)
    have liveY : IsUnit (y₀ (I 0)) := by
      change IsUnit ((y₀ ∘ I) 0)
      rw [same]
      exact live.isUnit
    let E₀ := cubicModelChartEquiv (R := ℂ) frame.cone flip second valid
    have atP : cubicModelEquations frame.cone P := (cubicModelClosedImage frame p).mp hp
    have base : y₀=P := congrArg Subtype.val (E₀.injective
      (show E₀ ⟨y₀,eqY,liveY⟩=E₀ ⟨P,atP,live.isUnit⟩ from Subtype.ext same))
    let v := frame.matrix⁻¹.mulVec y₁
    have vel : frame.matrix.mulVec v=y₁ := by
      simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using
        invertRight frame.matrix frame.det_ne y₁
    have eq : y.val=cubicDualPoint P (frame.matrix.mulVec v) := by
      rw [vel]
      funext i
      apply TrivSqZeroExt.ext
      · exact congrFun base i
      · rfl
    have hv := cubicTangentOfModelPoint frame p v hp a b s t (param.trans eq)
    refine ⟨⟨v,hv⟩,?_⟩
    funext j
    rw [proj,show (⟨v,hv⟩ : cubicAffineTangent x p).val=v from rfl,vel]
    exact congrArg (fun a : B => a.snd) (congrFun sel j)

/-- The affine cone tangent has dimension three on any of the unit charts
of the standard models. The dimension is computed on the full original ideal. -/
theorem cubicAffineTangentChartDimension {x : Fin 5 → K} (frame : CubicModelFrame x)
    (p : V) (hp : fibreCentreOnProjectedSurface x p) (flip second : Bool) (valid : second=true → frame.cone=false)
    (live : (frame.matrix.mulVec p) (cubicModelChartIndices frame.cone flip second 0)≠0) :
    Module.finrank ℂ (cubicAffineTangent x p)=3 := by
  let I := cubicModelChartIndices frame.cone flip second
  let f := chartTangentProjection frame p I
  let E := LinearEquiv.ofBijective f (tangentCoordinates frame p hp flip second valid live)
  simpa using E.finrank_eq

end
end SquareFreeQuintic
