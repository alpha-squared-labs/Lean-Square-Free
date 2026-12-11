/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Cubic.Vertices.CubicVertexTangent
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Rulings.CubicModelImage
import all SquareFreeQuintic.Geometry.Surfaces.Cubic.Classification.MinimalCubicConjugateCurve
import all SquareFreeQuintic.Geometry.Fibres.Boundary.Charts.FibreBoundaryCycleMap
import Mathlib.Tactic

/-! The cone case of the coordinate-hyperplane tangency exclusion. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial Matrix Fin.NatCast
noncomputable section
local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 5) ℂ
local notation "e" i => (Pi.single i (1:ℂ))
variable {K : Type} [Field K] [Algebra ℂ K]

private theorem moveSurfacePoint (D : Branch K) (σ : ℂ ≃+* ℂ) (τ : K ≃+* K)
    (π : Equiv.Perm (Fin 5)) (coeff : ∀ c,τ (algebraMap ℂ K c)=algebraMap ℂ K (σ c))
    (coordinates : ∀ i,τ (D.a i)=D.a (π i)/D.a (π 0)) (z : V) :
    fibreCentreOnProjectedSurface D.a (fun j => σ (z (π.symm j))) ↔ fibreCentreOnProjectedSurface D.a z := by
  let I := fibreCentreSurfaceIdeal D.a
  let S := movePolynomial σ π
  let y (j : Fin 5) := σ (z (π.symm j))
  have stable : I.map S.toRingHom=I :=
    surfaceStable D.a σ τ π coeff (D.unitCoords _).1 coordinates
  have mem (F : A) : S F∈I ↔ F∈I := by
    conv_lhs => rw [←stable]
    rw [Ideal.mem_map_iff_of_surjective S.toRingHom S.surjective]
    simp
  have value (F : A) : aeval y (S F)=σ (aeval z F) :=
    moveEvaluation σ σ π z y (by simp) (fun _ => by simp [y]) F
  constructor
  · intro onY F n hom zero
    have hm : (S F).IsHomogeneous n := (hom.map σ.toRingHom).rename_isHomogeneous
    have van : aeval D.a (S F)=0 := (fibreCentreSurfaceEquation D.a _ hm).mp
      ((mem F).mpr ((fibreCentreSurfaceEquation D.a _ hom).mpr zero))
    apply σ.injective
    rw [←value,map_zero]
    exact onY _ n hm van
  · intro onZ F n hom zero
    let G := S.symm F
    have hG : G.IsHomogeneous n := hom.rename_isHomogeneous.map σ.symm.toRingHom
    have van : aeval D.a G=0 := (fibreCentreSurfaceEquation D.a _ hG).mp ((mem G).mp
      ((S.apply_symm_apply F).symm ▸ (fibreCentreSurfaceEquation D.a _ hom).mpr zero))
    have eq := value G
    rwa [S.apply_symm_apply F,onZ G n hG van,map_zero] at eq

/-- The vertex of the cone in the original projective coordinates. -/
def cubicConeTip {x : Fin 5 → K} (frame : CubicModelFrame x) : V :=
  frame.matrix⁻¹.mulVec (e (4:Fin 5))

private theorem roundTrip {x : Fin 5 → K} (frame : CubicModelFrame x) (y : V) :
    frame.matrix.mulVec (frame.matrix⁻¹.mulVec y)=y := by
  simpa only [Algebra.algebraMap_self,RingHom.coe_id,Matrix.map_id] using invertRight frame.matrix frame.det_ne y

private theorem tipTranslation {x : Fin 5 → K} (frame : CubicModelFrame x) (cone : frame.cone=true)
    (y : V) (onY : fibreCentreOnProjectedSurface x y) (t : ℂ) :
    fibreCentreOnProjectedSurface x (y+t • cubicConeTip frame) := by
  rw [cubicModelClosedImage frame,Matrix.mulVec_add,Matrix.mulVec_smul,cubicConeTip,roundTrip,cone]
  have h : cubicModelEquations true (frame.matrix.mulVec y) :=
    cone ▸ (cubicModelClosedImage frame y).mp onY
  simpa [cubicModelEquations,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.single_apply] using h

private theorem tipTranslationUnique {x : Fin 5 → K} (frame : CubicModelFrame x) (cone : frame.cone=true)
    (w : V) (translate : ∀ y : V,fibreCentreOnProjectedSurface x y → fibreCentreOnProjectedSurface x (y+w)) :
    ∃ t : ℂ,w=t • cubicConeTip frame := by
  let W := frame.matrix.mulVec w
  have atP (y : V) (hy : cubicModelEquations true y) : cubicModelEquations true (y+W) := by
    let q := frame.matrix⁻¹.mulVec y
    have he : frame.matrix.mulVec q=y := roundTrip frame y
    have onQ : fibreCentreOnProjectedSurface x q := (cubicModelClosedImage frame q).mpr (by rw [cone,he]; exact hy)
    have res := (cubicModelClosedImage frame (q+w)).mp (translate q onQ)
    rwa [cone,Matrix.mulVec_add,he] at res
  have test₀ := atP (0:V) (by simp [cubicModelEquations])
  have test₁ := atP (e (0:Fin 5)) (by simp [cubicModelEquations])
  have test₂ := atP (e (3:Fin 5)) (by simp [cubicModelEquations])
  simp only [zero_add] at test₀
  have e₀ : (1+W 0)*W 2=W 1^2 := by simpa [Pi.add_apply,Pi.single_apply] using test₁.1
  have e₁ : (1+W 0)*W 3=W 1*W 2 := by simpa [Pi.add_apply,Pi.single_apply] using test₁.2.1
  have e₂ : W 0*(1+W 3)=W 1*W 2 := by simpa [Pi.add_apply,Pi.single_apply] using test₂.2.1
  have w₂ : W 2=0 := by linear_combination e₀-test₀.1
  have w₃ : W 3=0 := by linear_combination e₁-test₀.2.1
  have w₀ : W 0=0 := by linear_combination e₂-test₀.2.1
  have w₁ : W 1=0 := by
    have eq := test₀.1
    rw [w₀,zero_mul] at eq
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp eq.symm
  refine ⟨W 4, Matrix.mulVec_injective_of_det_ne_zero frame.det_ne ?_⟩
  rw [Matrix.mulVec_smul,cubicConeTip,roundTrip]
  change W=(W 4) • e (4:Fin 5)
  funext i
  fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,w₀,w₁,w₂,w₃]

/-- The Galois five-cycle preserves the line of the cone vertex, so every
original coordinate of the cone vertex is nonzero. -/
theorem cubicConeTipCoordinateNonzero (D : Branch K) (frame : CubicModelFrame D.a)
    (cone : frame.cone=true) : ∀ j : Fin 5, cubicConeTip frame j≠0 := by
  obtain ⟨ρ,σ,τ,π,cycle,coeff,_,act⟩ := branchFiveCycle D
  let f (w : V) (j : Fin 5) := σ (w (π.symm j))
  let t := cubicConeTip frame
  have preserve (w : V) : fibreCentreOnProjectedSurface D.a (f w) ↔ fibreCentreOnProjectedSurface D.a w :=
    moveSurfacePoint D σ.toRingEquiv τ π coeff (fun i => (act i).2.1) w
  have moveTip (y : V) (onY : fibreCentreOnProjectedSurface D.a y) :
      fibreCentreOnProjectedSurface D.a (y+f t) := by
    let pre (i : Fin 5) := σ.symm (y (π i))
    have same : f pre=y := by funext i; simp [f,pre]
    have onPre := (preserve pre).mp (same.symm ▸ onY)
    have onMoved := (preserve (pre+(1:ℂ) • t)).mpr (tipTranslation frame cone pre onPre 1)
    have eq : f (pre+(1:ℂ) • t)=y+f t := by
      funext j
      simp only [f,one_smul,Pi.add_apply,map_add]
      rw [show σ (pre (π.symm j))=y j from congrFun same j]
    exact eq ▸ onMoved
  obtain ⟨c,equation⟩ := tipTranslationUnique frame cone (f t) moveTip
  have nz : t≠0 := by
    intro h
    have hr := roundTrip frame (e (4:Fin 5))
    change frame.matrix.mulVec t=_ at hr
    rw [h,Matrix.mulVec_zero] at hr
    have v := congrFun hr 4
    simp at v
  have cn : c≠0 := by
    intro h
    rw [h,zero_smul] at equation
    apply nz
    funext j
    apply σ.injective
    simpa only [f,Equiv.symm_apply_apply,Pi.zero_apply,map_zero] using congrFun equation (π j)
  have next (i : Fin 5) (hi : t i=0) : t (π i)=0 := by
    have relation := congrFun equation (π i)
    simp only [f,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,hi,map_zero] at relation
    exact (mul_eq_zero.mp relation.symm).resolve_left cn
  intro i zero
  let j := ρ.symm i
  have orbit (m : ℕ) : t (ρ (j+(m:Fin 5)))=0 := by
    induction m with
    | zero => simpa [j] using zero
    | succ m ih => simpa only [cycle,Nat.cast_succ,add_assoc] using next _ ih
  apply nz
  funext k
  have hk := orbit (ρ.symm k-j).val
  simpa [add_sub_cancel] using hk

/-- On the cone, every other projective coordinate has a nonzero first
derivative at each coordinate vertex. -/
theorem cubicConeTangentCoordinateNonzero (D : Branch K) (frame : CubicModelFrame D.a)
    (cone : frame.cone=true) (p j : Fin 5) (other : j≠p)
    (onP : fibreCentreOnProjectedSurface D.a (e p)) :
    ∃ v : cubicVertexTangent D.a p, v.val.val j≠0 := by
  have tangent := cubicTangentOfContainedLine D.a (e p) (cubicConeTip frame)
    (tipTranslation frame cone _ onP)
  obtain ⟨v,values⟩ := cubicVertexRemoveRadial p onP _ tangent
  refine ⟨v,?_⟩
  rw [values j other]
  exact cubicConeTipCoordinateNonzero D frame cone j

end
end SquareFreeQuintic
