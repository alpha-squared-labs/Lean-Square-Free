/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import Mathlib.Tactic

/-! Rational coordinates of the two-dimensional affine charts at the cubic vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix IntermediateField
noncomputable section
variable {K : Type} [Field K] [Algebra ℂ K]

/-- The ruling chart with the designated pivot equal to one. -/
def cubicUnitModelPoint {R : Type*} [CommRing R] (cone flip second : Bool) (t : Fin 2 → R) : Fin 5 → R :=
  cubicModelPoint cone (if flip then t 0 else 1) (if flip then 1 else t 0)
    (if second then t 1 else 1) (if second then 1 else t 1)

/-- Polynomial coordinates of the cubic's chart with model pivot equal
to one, written in the original five coordinates. -/
def cubicUnitChartPoint {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    {R : Type*} [CommRing R] [Algebra ℂ R] (t : Fin 2 → R) : Fin 5 → R :=
  (frame.matrix⁻¹.map (algebraMap ℂ R)).mulVec (cubicUnitModelPoint frame.cone flip second t)

theorem cubicUnitChartMap {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (t : Fin 2 → R) :
    f ∘ cubicUnitChartPoint frame flip second t = cubicUnitChartPoint frame flip second (f ∘ t) := by
  rw [cubicUnitChartPoint,cubicUnitChartPoint,mapCoordinates]
  congr 1
  rw [cubicUnitModelPoint,cubicUnitModelPoint,mapPoint]
  cases flip <;> cases second <;> simp

private theorem unitPoint_restrict {R : Type*} [CommRing R] (cone flip second : Bool)
    (valid : second=true → cone=false) (t : Fin 2 → R) :
    cubicUnitModelPoint cone flip second t ∘ cubicModelChartIndices cone flip second = ![1,t 0,t 1] := by
  have forward : cubicUnitModelPoint cone false second t ∘ cubicModelChartIndices cone false second = ![1,t 0,t 1] := by
    cases cone <;> cases second
    · funext j; fin_cases j <;> simp [cubicUnitModelPoint,cubicModelPoint,cubicModelChartIndices]
    · funext j; fin_cases j <;> simp [cubicUnitModelPoint,cubicModelPoint,cubicModelChartIndices]
    · funext j; fin_cases j <;> simp [cubicUnitModelPoint,cubicModelPoint,cubicModelChartIndices]
    · cases valid rfl
  cases flip
  · exact forward
  · change (cubicModelPoint cone (t 0) 1 _ _ ∘ cubicModelReverse cone) ∘
      cubicModelChartIndices cone false second = _
    rw [cubicModelReverse_point]
    exact forward

/-- In the two chart directions the transformed point has its designated
coordinate values. The pivot is identically one. -/
theorem cubicUnitChartRestrict {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    (valid : second=true → frame.cone=false) {R : Type} [CommRing R] [Algebra ℂ R] (t : Fin 2 → R) :
    (frame.matrix.map (algebraMap ℂ R)).mulVec (cubicUnitChartPoint frame flip second t) ∘
      cubicModelChartIndices frame.cone flip second = ![1,t 0,t 1] := by
  rw [cubicUnitChartPoint,invertRight frame.matrix frame.det_ne]
  exact unitPoint_restrict frame.cone flip second valid t

private theorem unitPoint_restore {R : Type*} [Field R] (cone flip second : Bool)
    (valid : second=true → cone=false) (y : Fin 5 → R) (atY : cubicModelEquations cone y)
    (live : y (cubicModelChartIndices cone flip second 0)≠0) :
    let I := cubicModelChartIndices cone flip second
    let t := fun i : Fin 2 => y (I i.succ)/y (I 0)
    y=(y (I 0)) • cubicUnitModelPoint cone flip second t := by
  intro I t
  have base : cubicModelChartBase (y ∘ I) live.isUnit=y (I 1)/y (I 0) := by
    rw [cubicModelChartBase,Units.val_inv_eq_inv_val,IsUnit.unit_spec,div_eq_mul_inv,mul_comm]
    rfl
  have value : y (I 0)*t 1=y (I 2) := by
    change y (I 0)*(y (I 2)/y (I 0))=_
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ live]
  have eqn := (cubicModelChartPoint_restore cone flip second valid y atY live.isUnit).symm
  change y=cubicModelPoint cone (if flip then cubicModelChartBase (y ∘ I) live.isUnit else 1)
    (if flip then 1 else cubicModelChartBase (y ∘ I) live.isUnit) (if second then y (I 2) else y (I 0))
    (if second then y (I 0) else y (I 2)) at eqn
  rw [base] at eqn
  change y=cubicModelPoint cone (if flip then t 0 else 1) (if flip then 1 else t 0)
    (if second then y (I 2) else y (I 0)) (if second then y (I 0) else y (I 2)) at eqn
  conv_lhs => rw [eqn]
  have first : y (I 0)*(if second then t 1 else 1)=if second then y (I 2) else y (I 0) := by
    cases second <;> simp [value]
  have last : y (I 0)*(if second then 1 else t 1)=if second then y (I 0) else y (I 2) := by
    cases second <;> simp [value]
  rw [←first,←last]
  cases cone <;> funext j <;> fin_cases j <;>
    simp [cubicUnitModelPoint,cubicModelPoint,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- The unit chart recovers a point by dividing by its actual pivot.
The equality is in the original coordinates. -/
theorem cubicUnitChartRestore {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    (valid : second=true → frame.cone=false) {R : Type} [Field R] [Algebra ℂ R]
    (z : Fin 5 → R) (atZ : cubicModelEquations frame.cone ((frame.matrix.map (algebraMap ℂ R)).mulVec z))
    (live : ((frame.matrix.map (algebraMap ℂ R)).mulVec z) (cubicModelChartIndices frame.cone flip second 0)≠0) :
    let I := cubicModelChartIndices frame.cone flip second
    let y := (frame.matrix.map (algebraMap ℂ R)).mulVec z
    let t := fun i : Fin 2 => y (I i.succ)/y (I 0)
    z=(y (I 0)) • cubicUnitChartPoint frame flip second t := by
  intro I y t
  have restore := unitPoint_restore frame.cone flip second valid y atZ live
  calc
    z = (frame.matrix⁻¹.map (algebraMap ℂ R)).mulVec y := (invertLeft frame.matrix frame.det_ne z).symm
    _ = _ := by
      conv_lhs => rw [restore,Matrix.mulVec_smul]
      rfl

private theorem chartPivotNonzero {x : Fin 5 → K} (frame : CubicModelFrame x) (i : Fin 5)
    (p : Fin 5 → ℂ) (onP : fibreCentreOnProjectedSurface x p) (live : (frame.matrix.mulVec p) i≠0) :
    ((frame.matrix.map (algebraMap ℂ K)).mulVec x) i≠0 := by
  let H := fibreCentreLinearEquation (frame.matrix i)
  have val {R : Type} [CommRing R] [Algebra ℂ R] (y : Fin 5 → R) :
      aeval y H=((frame.matrix.map (algebraMap ℂ R)).mulVec y) i := by
    simp [H,fibreCentreLinearEquation,Matrix.mulVec,dotProduct]
  intro zero
  have h := onP H 1 (fibreCentreLinearEquationHom _) ((val x).trans zero)
  rw [val,Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] at h
  exact live h

/-- On a chart meeting the smooth vertex, the two coordinates generate
the original function field of the birational left projection. -/
theorem cubicUnitChartGeneric {x : Fin 5 → K} (frame : CubicModelFrame x) (flip second : Bool)
    (valid : second=true → frame.cone=false) (p : Fin 5 → ℂ)
    (onP : fibreCentreOnProjectedSurface x p)
    (live : (frame.matrix.mulVec p) (cubicModelChartIndices frame.cone flip second 0)≠0)
    (one : x 0=1) (gen : blockField x=⊤) (dim : Algebra.trdeg ℂ K=2) :
    ∃ (t : Fin 2 → K) (s : K), s≠0 ∧ x=s • cubicUnitChartPoint frame flip second t ∧
      AlgebraicIndependent ℂ t ∧ IntermediateField.adjoin ℂ (Set.range t)=⊤ := by
  let I := cubicModelChartIndices frame.cone flip second
  let y := (frame.matrix.map (algebraMap ℂ K)).mulVec x
  let t := fun i : Fin 2 => y (I i.succ)/y (I 0)
  let s := y (I 0)
  have sn : s≠0 := chartPivotNonzero frame (I 0) p onP live
  have onX := cubicModelEquationsOfImage frame x (fun _ _ _ hz => hz)
  have val : x=s • cubicUnitChartPoint frame flip second t :=
    cubicUnitChartRestore frame flip second valid x onX sn
  let E := IntermediateField.adjoin ℂ (Set.range t)
  let q (i : Fin 2) : E := ⟨t i,subset_adjoin ℂ _ ⟨i,rfl⟩⟩
  have chartMem (i : Fin 5) : cubicUnitChartPoint frame flip second t i∈E := by
    have eqn := congrFun (cubicUnitChartMap frame flip second E.val q) i
    exact eqn ▸ (cubicUnitChartPoint frame flip second q i).property
  have smem : s∈E := by
    have p0 : s * cubicUnitChartPoint frame flip second t 0=1 :=
      (congrFun val 0).symm.trans one
    rw [eq_inv_of_mul_eq_one_left p0]
    exact E.inv_mem (chartMem 0)
  have top : E=⊤ := by
    apply top_unique
    rw [←gen]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [show x i=s*cubicUnitChartPoint frame flip second t i from congrFun val i]
    exact E.mul_mem smem (chartMem i)
  have alg : Algebra.IsAlgebraic E K := by rw [top]; infer_instance
  have ind : AlgebraicIndependent ℂ t :=
    ((IntermediateField.isAlgebraic_adjoin_iff_top.mp alg).isTranscendenceBasis_of_lift_le_trdeg_of_finite
      ℂ t (by simp [dim])).1
  exact ⟨t,s,sn,val,ind,top⟩

end
end SquareFreeQuintic
