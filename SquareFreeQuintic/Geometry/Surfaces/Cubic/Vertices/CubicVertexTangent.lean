/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicChartTangent
public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicCoordinateVertices
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Projections.CubicFiniteCharts
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelPoints
import Mathlib.Tactic

/-! Smooth charts and triples of tangent coordinates at the vertices. -/

@[expose] public section
namespace SquareFreeQuintic
open Module Matrix
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "e" i => (Pi.single i (1:ℂ))
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem smulAxis (p : Fin 5) (s : ℂ) : s • (e p)=Pi.single p s := by
  funext j
  by_cases hj : j=p <;> simp [hj,Pi.single_eq_of_ne,Pi.smul_apply,smul_eq_mul]

private theorem coneBaseAtVertex {x : Fin 5 → K} (frame : CubicModelFrame x) (cone : frame.cone=true)
    (vertices : ∀ i : Fin 5,fibreCentreOnProjectedSurface x (e i))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    (p : Fin 5) :
    (frame.matrix.mulVec (e p)) 0≠0 ∨ (frame.matrix.mulVec (e p)) 3≠0 := by
  let Y := frame.matrix.mulVec (e p)
  by_contra! bad
  have atP : cubicModelEquations true Y := cone ▸ (cubicModelClosedImage frame (e p)).mp (vertices p)
  have mid₁ : Y 1=0 := by
    have h : Y 0*Y 2=Y 1^2 := atP.1
    rw [show Y 0=0 from bad.1,zero_mul] at h
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
  have mid₂ : Y 2=0 := by
    have h : Y 1*Y 3=Y 2^2 := atP.2.2
    rw [mid₁,zero_mul] at h
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
  have tip : Y=![0,0,0,0,Y 4] := by
    funext j
    fin_cases j <;> first | exact bad.1 | exact bad.2 | exact mid₁ | exact mid₂ | rfl
  have other : ∀ p : Fin 5,∃ q : Fin 5,p≠q := by decide
  obtain ⟨q,pq⟩ := other p
  have atQ : cubicModelEquations true (frame.matrix.mulVec (e q)) :=
    cone ▸ (cubicModelClosedImage frame (e q)).mp (vertices q)
  obtain ⟨a,b,s,u,_,rep⟩ := cubicModelPoint_of_equations true _ atQ
  apply noLine p q pq
  intro c d
  rw [←smulAxis p c,←smulAxis q d,cubicModelClosedImage frame,Matrix.mulVec_add,
    Matrix.mulVec_smul,Matrix.mulVec_smul,cone]
  change cubicModelEquations true (c • Y+d • (frame.matrix.mulVec (e q)))
  rw [←rep,tip]
  have value : c • ![0,0,0,0,Y 4]+d • cubicModelPoint true a b s u=
      cubicModelPoint true a b (d*s) (c*Y 4+d*u) := by
    funext i
    fin_cases i <;> simp [cubicModelPoint,Pi.add_apply,smul_eq_mul,mul_assoc]
  rw [value]
  exact cubicModelPoint_equations ..

private theorem vertexUnitChart {x : Fin 5 → K} (frame : CubicModelFrame x)
    (vertices : ∀ i : Fin 5,fibreCentreOnProjectedSurface x (e i))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    (p : Fin 5) :
    ∃ flip second : Bool,(second=true → frame.cone=false) ∧
      (frame.matrix.mulVec (e p)) (cubicModelChartIndices frame.cone flip second 0)≠0 := by
  let Y := frame.matrix.mulVec (e p)
  cases cn : frame.cone
  · have atP : cubicModelEquations false Y := cn ▸ (cubicModelClosedImage frame (e p)).mp (vertices p)
    have nz : Y≠0 := by
      intro empty
      have h := Matrix.mulVec_injective_of_det_ne_zero frame.det_ne
        (empty.trans (Matrix.mulVec_zero frame.matrix).symm : frame.matrix.mulVec (e p)=frame.matrix.mulVec 0)
      have val := congrFun h p
      simp at val
    have live : Y 0≠0 ∨ Y 1≠0 ∨ Y 2≠0 ∨ Y 4≠0 := by
      by_contra! all
      have v : Y 2*Y 4=Y 3^2 := atP.1
      rw [all.2.2.1,zero_mul] at v
      have third := (pow_eq_zero_iff (by decide : 2≠0)).mp v.symm
      apply nz
      funext i
      fin_cases i <;> first | exact all.1 | exact all.2.1 | exact all.2.2.1 | exact third | exact all.2.2.2
    rcases live with h|h|h|h
    · exact ⟨false,false,fun _ => rfl,h⟩
    · exact ⟨true,false,fun _ => rfl,h⟩
    · exact ⟨false,true,fun _ => rfl,h⟩
    · exact ⟨true,true,fun _ => rfl,h⟩
  · obtain h|h := coneBaseAtVertex frame cn vertices noLine p
    · exact ⟨false,false,by decide,h⟩
    · exact ⟨true,false,by decide,h⟩

/-- The normalizing coordinate as a linear form on the affine cone tangent. -/
def cubicVertexNormal (x : Fin 5 → K) (p : Fin 5) :
    (cubicAffineTangent x (e p)) →ₗ[ℂ] ℂ := (LinearMap.proj p).domRestrict _

/-- The tangent in the original dehomogenized chart at the coordinate
vertex. Its directions have zero in the normalized coordinate. -/
def cubicVertexTangent (x : Fin 5 → K) (p : Fin 5) :
    Submodule ℂ (cubicAffineTangent x (e p)) := (cubicVertexNormal x p).ker

/-- Removing the radial component of an affine tangent direction keeps all
four coordinates of the corresponding normalized tangent direction. -/
theorem cubicVertexRemoveRadial {x : Fin 5 → K} (p : Fin 5)
    (hp : fibreCentreOnProjectedSurface x (e p)) (w : V)
    (hw : w∈cubicAffineTangent x (e p)) :
    ∃ v : cubicVertexTangent x p,∀ i : Fin 5,i≠p → v.val.val i=w i := by
  let v := w-(w p) • e p
  let T := cubicAffineTangent x (e p)
  have inside : v∈T := T.sub_mem hw (T.smul_mem _ (cubicAffineTangent_radial x _ hp))
  have normal : (⟨v,inside⟩ : T)∈cubicVertexTangent x p := by
    change v p=0
    simp [v,Pi.smul_apply,smul_eq_mul]
  refine ⟨⟨⟨v,inside⟩,normal⟩,fun i ip => ?_⟩
  change v i=w i
  simp [v,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne ip]

private theorem axisOutsideTangent {x : Fin 5 → K} (frame : CubicModelFrame x)
    (vertices : ∀ i : Fin 5,fibreCentreOnProjectedSurface x (e i))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    {p q : Fin 5} (apart : q≠p) : (e q)∉cubicAffineTangent x (e p) := by
  intro h
  apply noLine p q apart.symm
  intro s t
  rw [←smulAxis p s,←smulAxis q t]
  exact cubicSecantInTangent frame _ _ (vertices p) (vertices q) h s t

/-- Each coordinate vertex has a smooth unit chart and a two-dimensional
projective tangent. Any three of its four nonconstant ambient coordinates
jointly determine the tangent vector. -/
theorem cubicVertexTangentOfModel {x : Fin 5 → K} (frame : CubicModelFrame x)
    (vertices : ∀ i : Fin 5,fibreCentreOnProjectedSurface x (e i))
    (noLine : ∀ i j : Fin 5,i≠j → ¬∀ s t : ℂ,fibreCentreOnProjectedSurface x (Pi.single i s+Pi.single j t))
    (p : Fin 5) :
    Module.finrank ℂ (cubicVertexTangent x p)=2 ∧
      ∀ q : Fin 5,q≠p →
        Function.Injective (fun v : cubicVertexTangent x p => fun i : {i : Fin 5 // i≠p ∧ i≠q} => v.val.val i) := by
  obtain ⟨flip,second,valid,live⟩ := vertexUnitChart frame vertices noLine p
  have rank := cubicAffineTangentChartDimension frame (e p) (vertices p) flip second valid live
  let f := cubicVertexNormal x p
  have surj : Function.Surjective f := by
    intro s
    refine ⟨⟨s • e p,(cubicAffineTangent x (e p)).smul_mem s (cubicAffineTangent_radial x _ (vertices p))⟩,?_⟩
    change (s • e p) p=s
    simp [Pi.smul_apply,smul_eq_mul]
  have dim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self,rank] at dim
  refine ⟨by change Module.finrank ℂ f.ker=2; omega,?_⟩
  intro q apart u v eqn
  let δ := u.val.val-v.val.val
  have tan : δ∈cubicAffineTangent x (e p) :=
    (cubicAffineTangent x (e p)).sub_mem u.val.property v.val.property
  have up : u.val.val p=0 := u.property
  have vp : v.val.val p=0 := v.property
  have zp : δ p=0 := by simp [δ,up,vp]
  have zs (i : Fin 5) (ip : i≠p) (iq : i≠q) : δ i=0 :=
    sub_eq_zero.mpr (congrFun eqn ⟨i,ip,iq⟩)
  have shape : δ=(δ q) • (e q) := by
    funext i
    by_cases iq : i=q
    · simp [iq,Pi.smul_apply,smul_eq_mul]
    · have zero : δ i=0 := by
        by_cases ip : i=p
        · exact ip ▸ zp
        · exact zs i ip iq
      simp [zero,Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne iq]
  have zq : δ q=0 := by
    by_contra nz
    have ht := (cubicAffineTangent x (e p)).smul_mem (δ q)⁻¹ tan
    have h : (δ q)⁻¹ • δ = (e q) := by
      calc
        (δ q)⁻¹ • δ = (δ q)⁻¹ • ((δ q) • (e q)) := congrArg (fun z : V => (δ q)⁻¹ • z) shape
        _ = (e q) := by rw [smul_smul,inv_mul_cancel₀ nz,one_smul]
    exact axisOutsideTangent frame vertices noLine apart (h ▸ ht)
  have z : δ=0 := shape.trans (by rw [zq,zero_smul])
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp z))

/-- The cubic-window assumptions imply the smooth tangent dimension and
the three-coordinate property at every actual coordinate vertex. -/
theorem cubicSpanWindowVertexTangent (D : Branch K) (full : fullProjections D 2) {d : ℕ → ℕ}
    (mixed : MixedDegrees D 2 d) (three : d 0=3)
    (unit : ∀ I : Fin 3 ↪ Fin 5,∃ (l s : ℕ) (P : BiPoly 3),
      sectionEquation D I P l s ∧ Module.finrank (pairedField D I) K*s=1) :
    ∀ p : Fin 5, Module.finrank ℂ (cubicVertexTangent D.a p)=2 ∧
      ∀ q : Fin 5,q≠p →
        Function.Injective (fun v : cubicVertexTangent D.a p => fun i : {i : Fin 5 // i≠p ∧ i≠q} => v.val.val i) := by
  obtain ⟨gen,deg,ind⟩ := cubicSpanWindowImage D full mixed three unit
  have model := minimalCubicSurface D.a D.normalized.1 ind deg
  obtain ⟨frame⟩ := minimalCubicModelFrame D.a D.normalized.1 gen full.1 model
  exact cubicVertexTangentOfModel frame (cubicSpanWindowCoordinateVertices D full mixed three unit)
    (minimalCubicBranchNoCoordinateLine D D.a (Or.inl rfl) ind deg)

end
end SquareFreeQuintic
