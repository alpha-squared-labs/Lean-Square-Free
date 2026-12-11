/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentHilbert
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentPencilRotation
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreBaseChart
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentMixedDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicLocalLength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChartColength
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentHilbert
import SquareFreeQuintic.Geometry.Hilbert.MixedHilbertDiagonal
import Mathlib.Tactic

/-! The right self-intersection lower bound for the remaining tangent quadric. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial Submodule
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

private def tangentSegreSection (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) : B →ₐ[ℂ] P :=
  aeval (chartLeftSection ρ c E)

private theorem tangentSegreSectionAffine (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (F : B) :
    quadricSegreDehomogenize (tangentSegreSection ρ c E F)=quadricTangentAffineSection ρ c E F := by
  rw [tangentSegreSection,comp_aeval_apply,funext (chartLeftSectionAffine ρ c E)]
  rfl

private theorem tangentSegreSectionHom (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    {F : B} {n : ℕ} (hom : F.IsHomogeneous n) : (tangentSegreSection ρ c E F).IsHomogeneous n := by
  simpa only [tangentSegreSection,one_mul] using hom.aeval _ (chartLeftSectionHom ρ c E)

private theorem tangentSegreSectionValue (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (z : W) (F : B) :
    aeval z (tangentSegreSection ρ c E F)=aeval (quadricTangentNormalize ρ c (E.symm z)) F := by
  rw [tangentSegreSection,comp_aeval_apply,funext (fun j => chartLeftSectionValue ρ c E j z)]

private theorem tangentAffineCoordinate (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (i : Fin 5)
    (live : c (ρ i)≠0) :
    quadricTangentAffineSection ρ c E (C ((c (ρ i))⁻¹)*X i)=
      quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i) := by
  simp only [quadricTangentAffineSection,map_mul,aeval_X,aeval_C,MvPolynomial.algebraMap_eq,
    ←mul_assoc,←C_mul,inv_mul_cancel₀ live,C_1,one_mul]

set_option maxHeartbeats 2200000 in
/-- The pencil of bidegree `(6, 6)` on the remaining tangent branch has `J² ≥ 20`.
The chart contains the support of the complete pencil base, including
points on the boundary rulings of the original chart. -/
theorem quadricTangentSmallPencilRightDegree {K : Type} [Field K] [Algebra ℂ K]
    {D : Branch K} {c : V} {d : ℕ → ℕ} (m : QuadricTangentSmallPencil D c (d 1)) (live : ∀ i,c i≠0)
    (full : fullProjections D 2) (mixed : MixedDegrees D 2 d)
    (relation : ∑ j,c j • D.a j=0)
    (occupied : ∀ i, fibreCentreOnProjectedSurface D.a
      (quadricLeftCentre c (m.numbering i) (m.numbering (i+1))))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      (∀ i, σ (D.θ (m.numbering i))=D.θ (m.numbering (π i))) ∧ ∀ i, π (i+1)=π i+1 ∨ π (i+1)=π i-1) :
    20≤d 2 := by
  classical
  let ρ := m.numbering
  let θ := D.θ ∘ ρ
  obtain ⟨P₁,agree⟩ := quadricTangentSmallPencilLift m live
  have rotation := quadricTangentPencilCentreOrdersConstant m live relation occupied orbit P₁ agree
  obtain ⟨η,r,δ,ηn,rn,sq,coords⟩ := m.normalizedChart
  let h := η^2/2
  have hn : h≠0 := div_ne_zero (pow_ne_zero _ ηn) (by norm_num)
  have oldModel := quadricTangentNormalizedDeterminant ρ c live m.chart η r δ rn sq coords
  let f := quadricTangentAffineSection ρ c m.chart
  let F := tangentSegreSection ρ c m.chart P₁.numerator
  let G := tangentSegreSection ρ c m.chart P₁.denominator
  have fN : f P₁.numerator=m.numerator := by
    apply MvPolynomial.funext
    intro q
    simp only [←aeval_eq_eval,f,tangentAffineSectionEval]
    exact (agree q).1
  have fL : f P₁.denominator=m.denominator := by
    apply MvPolynomial.funext
    intro q
    simp only [←aeval_eq_eval,f,tangentAffineSectionEval]
    exact (agree q).2
  have timeLive : D.n≠0 := fun z => full.2.2.2 (z ▸ isAlgebraic_zero)
  have numLive : m.numerator≠0 := by
    intro zero
    have t := m.time
    rw [zero,map_zero] at t
    exact m.denominatorLive (m.independent (((mul_eq_zero.mp t.symm).resolve_left timeLive).trans (map_zero _).symm))
  have fp : quadricSegreDehomogenize F=m.numerator :=
    (tangentSegreSectionAffine ρ c m.chart P₁.numerator).trans fN
  have gp : quadricSegreDehomogenize G=m.denominator :=
    (tangentSegreSectionAffine ρ c m.chart P₁.denominator).trans fL
  obtain ⟨M,T,det,pivots,cover⟩ :=
    quadricSegrePencilBaseChart F G (tangentSegreSectionHom ρ c m.chart P₁.numeratorHom)
      (tangentSegreSectionHom ρ c m.chart P₁.denominatorHom)
      (fp.symm ▸ numLive) (gp.symm ▸ m.denominatorLive) (by rw [fp,gp]; exact m.primitive)
      (fun j => by rw [fp,gp,m.axisDegree,m.degreeSix])
  let E := m.chart.trans M
  have model (w : W) : E w 0*E w 3-E w 1*E w 2=h*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w) :=
    (det (m.chart w)).trans (oldModel w)
  have normZero : quadricTangentNormalize ρ c 0=0 := by
    simpa only [zero_smul] using normalizedScale ρ c 0 0
  have inside (x : V) (xn : x≠0) (sum : (∑ j,x j)=0) (form : quadricTangentNormalizedForm x=0)
      (nx : aeval x P₁.numerator=0) (lx : aeval x P₁.denominator=0) :
      E (quadricTangentLeftVector ρ c x) 3≠0 := by
    let w := quadricTangentLeftVector ρ c x
    let z := m.chart w
    have p : quadricTangentNormalize ρ c w=x := quadricTangentNormalizeLeftVector ρ c live x sum
    have zn : z≠0 := by
      intro eq
      have wz := m.chart.injective (eq.trans (map_zero m.chart).symm)
      exact xn (by rw [←p,wz,normZero])
    have detZ := oldModel w
    rw [p,form,mul_zero] at detZ
    have aF : aeval z F=0 := by
      rw [show F=tangentSegreSection ρ c m.chart P₁.numerator from rfl,tangentSegreSectionValue,
        show m.chart.symm z=w from m.chart.symm_apply_apply w,p,nx]
    have aG : aeval z G=0 := by
      rw [show G=tangentSegreSection ρ c m.chart P₁.denominator from rfl,tangentSegreSectionValue,
        show m.chart.symm z=w from m.chart.symm_apply_apply w,p,lx]
    obtain ⟨y,ht,s,sn,eq⟩ := cover z zn (sub_eq_zero.mp detZ) aF aG
    change M z 3≠0
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero sn (pivots y ht)
  let g := quadricTangentAffineSection ρ c E
  let N := g P₁.numerator
  let L := g P₁.denominator
  have nn : N≠0 := fun z => numLive
    (fN.symm.trans ((sectionChartKernelAgreement ρ c live m.chart E h hn oldModel model _ P₁.numeratorHom).mpr z))
  have ln : L≠0 := fun z => m.denominatorLive
    (fL.symm.trans ((sectionChartKernelAgreement ρ c live m.chart E h hn oldModel model _ P₁.denominatorHom).mpr z))
  let project (z : W) : Fin 2 → ℂ := ![z 1/z 3,z 2/z 3]
  have prim : IsRelPrime N L := by
    apply quadricAffineProperOfFinite nn (T.image (project ∘ M))
    intro q nq lq
    let y := quadricAffineSegrePoint q
    let z := M.symm y
    have defZ : M z=y := M.apply_symm_apply y
    have zn : z≠0 := by
      intro eq
      have yZero : y=0 := by rw [←defZ,eq,map_zero]
      exact (one_ne_zero : (1:ℂ)≠0) (congrFun yZero 3)
    have detZ : z 0*z 3=z 1*z 2 := by
      have dd := det z
      rw [defZ] at dd
      exact sub_eq_zero.mp (dd.symm.trans (by simp [y,quadricAffineSegrePoint]))
    have fn : aeval z F=0 := by
      rw [show F=tangentSegreSection ρ c m.chart P₁.numerator from rfl,tangentSegreSectionValue]
      exact ((tangentAffineSectionEval ρ c E q P₁.numerator).symm.trans (congrFun (aeval_eq_eval q) N)).trans nq
    have gn : aeval z G=0 := by
      rw [show G=tangentSegreSection ρ c m.chart P₁.denominator from rfl,tangentSegreSectionValue]
      exact ((tangentAffineSectionEval ρ c E q P₁.denominator).symm.trans (congrFun (aeval_eq_eval q) L)).trans lq
    obtain ⟨w,hw,t,tn,eq⟩ := cover z zn detZ fn gn
    apply mem_image.mpr
    refine ⟨w,hw,?_⟩
    have scaled : y=t • M w := (defZ.symm.trans (congrArg M eq)).trans (map_smul _ _ _)
    have v : project (t • M w)=project (M w) := by
      funext i; fin_cases i <;> exact mul_div_mul_left _ _ tn
    have qv : project y=q := by funext i; fin_cases i <;> simp [project,y,quadricAffineSegrePoint]
    exact (v.symm.trans (congrArg project scaled.symm)).trans qv
  let LC (i : Fin 5) : B := C ((c (ρ i))⁻¹)*X i
  let RC (i : Fin 5) : B := C ((c (ρ i))^2)*P₁.cofactor i
  let right (i : Fin 5) := tangentSegreSection ρ c E (RC i)
  have dLC (i : Fin 5) : (LC i).IsHomogeneous 1 := (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have dRC (i : Fin 5) : (RC i).IsHomogeneous 4 := (isHomogeneous_C _ _).mul (P₁.cofactorHom i)
  have valueG (i : Fin 5) : quadricSegreDehomogenize (right i)=quadricTangentAffineCofactor ρ c E P₁ i := by
    rw [tangentSegreSectionAffine]
    simp only [RC,quadricTangentAffineCofactor,map_mul,map_pow,show ∀ a : ℂ,
      quadricTangentAffineSection ρ c E (C a)=C a from fun a => g.commutes a]
  have away (z : W) (zn : z≠0) (zz : z 3=0) (detZ : z 0*z 3=z 1*z 2) : ∃ i, aeval z (right i)≠0 := by
    by_contra! van
    let w := E.symm z
    let x := quadricTangentNormalize ρ c w
    have phys : E w=z := E.apply_symm_apply z
    have xx : quadricTangentLeftVector ρ c x=w := quadricTangentLeftVectorNormalize ρ c live w
    have xn : x≠0 := fun zero => zn (by rw [←phys,←xx,zero,map_zero,map_zero])
    have sq := model w
    rw [phys,sub_eq_zero.mpr detZ] at sq
    have form : quadricTangentNormalizedForm x=0 := (mul_eq_zero.mp sq.symm).resolve_left hn
    have sum := quadricTangentNormalizeSum ρ c live w
    have root (i : Fin 5) : aeval x P₁.numerator=θ i*aeval x P₁.denominator := by
      have zero := van i
      rw [show right i=tangentSegreSection ρ c E (RC i) from rfl,tangentSegreSectionValue] at zero
      change aeval x (RC i)=0 at zero
      rw [show RC i=C ((c (ρ i))^2)*P₁.cofactor i from rfl,map_mul,aeval_C,Algebra.algebraMap_self_apply] at zero
      exact sub_eq_zero.mp (by rw [P₁.rootIdentity x sum form i,
        (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (live _)),mul_zero])
    have lz : aeval x P₁.denominator=0 := (mul_eq_zero.mp (show (θ 0-θ 1)*aeval x P₁.denominator=0 by
      linear_combination root 1-root 0)).resolve_left (sub_ne_zero.mpr ((D.distinct.comp ρ.injective).ne (by decide)))
    have nz := root 0
    rw [lz,mul_zero] at nz
    exact inside x xn sum form nz lz (by rw [xx,phys,zz])
  have ideal (s : ℕ) := quadricTangentCofactorChartColength ρ c live E h hn model θ
    (D.distinct.comp ρ.injective) P₁ rotation inside nn ln prim s
  have bEq : quadricSegreDehomogenize ∘ right=quadricTangentAffineCofactor ρ c E P₁ := funext valueG
  apply quadricTangentRightDegreeOfColength D mixed right (fun i => tangentSegreSectionHom ρ c E (dRC i)) away
  · let I := Ideal.span (Set.range (quadricSegreDehomogenize ∘ right))
    change ∀ s : ℕ, Module.Finite ℂ (A ⧸ (I^s)) ∧ finrank ℂ (A ⧸ (I^s))≤12*(s+1).choose 2
    have sameIdeal : I=Ideal.span (Set.range (quadricTangentAffineCofactor ρ c E P₁)) :=
      congrArg (fun b : Fin 5 → A => Ideal.span (Set.range b)) bEq
    rw [sameIdeal]
    exact ideal
  · intro n s
    obtain ⟨b,t,tn,root,values,_⟩ := quadricTangentSmallPencilCofactors m live full
    have oldC (i : Fin 5) : f (RC i)=b (ρ i) := by
      let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c m.chart (ρ i)
      have an : a≠0 := fun eq => (D.unitCoords (ρ i)).1 (by
        have orig := m.original (ρ i)
        change aeval m.point a=m.scale*D.a (ρ i) at orig
        rw [eq,map_zero] at orig
        exact (mul_eq_zero.mp orig.symm).resolve_left m.scaleLive)
      have h₁ := tangentAffinePencilIdentity ρ c live m.chart h hn oldModel θ P₁ i
      change f P₁.numerator-C (D.θ (ρ i))*f P₁.denominator=a^2*quadricTangentAffineCofactor ρ c m.chart P₁ i at h₁
      rw [fN,fL,root] at h₁
      have same := (mul_right_inj' (pow_ne_zero 2 an)).mp h₁.symm
      simpa only [RC,quadricTangentAffineCofactor,map_mul,map_pow,show ∀ a : ℂ,f (C a)=C a from fun a => f.commutes a]
        using same
    have old : biHilbert (f ∘ LC) (f ∘ RC) n s=biHilbert (D.a ∘ ρ) (D.b ∘ ρ) n s :=
      biHilbertScaledImage (aeval m.point) m.independent _ _ _ _ m.scale t m.scaleLive tn
        (fun i => by change aeval m.point (f (LC i))=_; rw [tangentAffineCoordinate ρ c m.chart i (live _)]
                     exact m.original (ρ i))
        (fun i => by change aeval m.point (f (RC i))=_; rw [oldC]; exact values (ρ i)) n s
    have reindex : biHilbert (D.a ∘ ρ) (D.b ∘ ρ) n s=biHilbert D.a D.b n s := by
      rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,
        ρ.surjective.range_comp D.a,ρ.surjective.range_comp D.b]
    have future := quadricTangentHilbertChartChange ρ c live m.chart E h hn oldModel model LC RC dLC dRC n s
    rw [←reindex,←old,future,biHilbert,biMonomialSpanPowers]
    rw [show g ∘ LC=(fun i => quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)) from
      funext (fun i => tangentAffineCoordinate ρ c E i (live _)),tangentChartBoxPowers,
      show g ∘ RC=quadricSegreDehomogenize ∘ right from funext (fun i => (tangentSegreSectionAffine ρ c E (RC i)).symm)]

end
end SquareFreeQuintic
