/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentPencilDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentTrace
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentDegreeFive
import SquareFreeQuintic.Geometry.Surfaces.Quadric.Transverse.QuadricTransverseChartPoints
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentParameters
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftCentres
import Mathlib.Tactic

/-! The degree of the actual primitive pencil in the tangent branch. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "U" => Polynomial ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

set_option maxHeartbeats 1250000 in
/-- One reciprocal Segre chart contains all five occupied tangent centres. -/
theorem quadricTangentCentresInChart {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (occupied : ∀ i, fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ (i+1))))
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0)
    (coords : quadricTangentChartCoordinates ρ c E η r δ) (Q : QuadraticForm ℂ W)
    (model : ∀ w, quadricChartForm 1 (E w)=Q w)
    (pointModel : ∀ v : V, (∑ i,c i*v i=0) →
      (fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))=0)) :
    ∀ i, ∃ (x : Fin 2 → ℂ) (s : ℂ), s≠0 ∧ ∀ j,
      eval x (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E j)=
        s*quadricLeftCentre c (ρ i) (ρ (i+1)) j := by
  intro i
  let e := quadricTangentCoordinateFrame ρ
  let p := quadricLeftCentre c (ρ i) (ρ (i+1))
  let w := p ∘ cubicCommonPlaneCoordinates e
  have relation : ∑ k,c k*p k=0 := quadricLeftCentreRelation c live _ _
  have on : Q w=0 := (pointModel p relation).mp (occupied i)
  have recovered : cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w=p :=
    cubicCommonSpaceLiftReconstruct e c (live _) p (by simpa using relation)
  have value (k : Fin 5) : c (ρ k)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c w (ρ k)=
      (if k=i then 1 else 0)-(if k=i+1 then 1 else 0) := by
    rw [recovered,show p=quadricLeftCentre c (ρ i) (ρ (i+1)) from rfl,quadricLeftCentre,Pi.sub_apply,mul_sub]
    have scalar (j : Fin 5) : c (ρ k)*(Pi.single (ρ j) (c (ρ j))⁻¹ : V) (ρ k)=if k=j then 1 else 0 := by
      by_cases eq : k=j <;> simp [eq,ρ.injective.eq_iff,live]
    rw [scalar,scalar]
  unfold quadricTangentChartCoordinates at coords
  have pivot := (coords w).2.2
  simp only [value] at pivot
  have nonzeroRational (j : Fin 5) :
      let f (k : Fin 5) : ℂ := (if k=j then 1 else 0)-(if k=j+1 then 1 else 0)
      f 0+f 3/2+3*f 4/4+f 2/4≠0 := by
    intro f
    fin_cases j <;> norm_num [f]
  have nonzero : E w 3≠0 := by
    rw [pivot]
    exact mul_ne_zero (mul_ne_zero ηn (inv_ne_zero rn)) (nonzeroRational i)
  exact quadricChartRealizePoint 1 e c (live _) E Q model p relation on nonzero

private def tangentConicDirection (r δ : ℂ) : Fin 2 → ℂ :=
  ![2*r/((1-δ)/2),2*r/((1+δ)/2)]

private def tangentConicVector {R : Type*} [CommRing R] (half t : R) : Fin 5 → R :=
  ![-half^2*(t-1)^2,half^2*(t+1)^2,-half*t*(t+1),0,half*t*(t-1)]

set_option maxHeartbeats 1600000 in
private theorem tangentConicChartValues (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (rn : r≠0) (sq : δ^2=5)
    (coordinates : quadricTangentChartCoordinates ρ c E η r δ) :
    let v := tangentConicDirection r δ
    let q := -(η*r⁻¹)/4
    let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E
    ∀ j : Fin 5,
      Polynomial.C q*Polynomial.C (c (ρ j))*quadricTangentTrace v (a (ρ j)) =
        tangentConicVector (Polynomial.C (1/2:ℂ)) (Polynomial.X:U) j := by
  intro v q a j
  let e := quadricTangentCoordinateFrame ρ
  let α := (1+δ)/2
  let β := (1-δ)/2
  have prod : α*β = -1 := by dsimp only [α,β]; linear_combination -sq/4
  have αn : α≠0 := fun h => by rw [h,zero_mul] at prod; norm_num at prod
  have βn : β≠0 := fun h => by rw [h,mul_zero] at prod; norm_num at prod
  have v0 : v 0 = -(2*r*α) := by
    change (2*r)/β = _
    apply (div_eq_iff βn).mpr
    linear_combination (2*r)*prod
  have v1 : v 1 = -(2*r*β) := by
    change (2*r)/α = _
    apply (div_eq_iff αn).mpr
    linear_combination (2*r)*prod
  have q0 : q*v 0=η*α/2 := by
    rw [v0]
    dsimp only [q]
    field_simp [rn]
    ring
  have q1 : q*v 1=η*β/2 := by
    rw [v1]
    dsimp only [q]
    field_simp [rn]
    ring
  have q01 : q*(v 0*v 1)=η*r := by
    rw [← mul_assoc,q0,v1]
    linear_combination -(η*r)*prod
  apply Polynomial.funext
  intro t
  let x : V := tangentConicVector (1/2:ℂ) t
  let y (k : Fin 5) := x (ρ.symm k)/c k
  let z := y ∘ cubicCommonPlaneCoordinates e
  let p (k : Fin 2) := v k*t
  have normalize (k : Fin 5) : c (ρ k)*y (ρ k)=x k := by
    simp only [y,Equiv.symm_apply_apply]
    exact mul_div_cancel₀ _ (live _)
  have sum : ∑ k,c k*y k=0 := by
    rw [← Equiv.sum_comp ρ (fun k => c k*y k)]
    simp only [normalize,Fin.sum_univ_five]
    change -(1/2:ℂ)^2*(t-1)^2+(1/2)^2*(t+1)^2+(-(1/2)*t*(t+1))+0+(1/2)*t*(t-1)=0
    ring
  have recovered : cubicCommonSpaceLift e c z=y :=
    cubicCommonSpaceLiftReconstruct e c (live _) y (by simpa using sum)
  have value (k : Fin 5) :
      c (ρ k)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c z (ρ k)=x k := by
    change c (ρ k)*cubicCommonSpaceLift e c z (ρ k)=x k
    rw [recovered,normalize]
  unfold quadricTangentChartCoordinates at coordinates
  have data := coordinates z
  simp only [value] at data
  have relation : E z=q • quadricChartPoint 1 p := by
    funext k
    fin_cases k
    · change E z 0=q*(p 0*p 1)
      rw [data.1]
      have eq : q*(p 0*p 1)=η*r*t^2 := by dsimp only [p]; linear_combination (t^2)*q01
      rw [eq]
      change η*r*((1/2)*t*(t-1)-(-(1/2)*t*(t+1)))=η*r*t^2
      ring
    · change E z 1=q*p 0
      have h := data.2.1 1
      simp only [show (1:Fin 2)≠0 by decide,ite_false,
        show (Fin.castSucc ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) 1)).succ=1 by decide] at h
      change 2*E z 1=η*(2*β*0-α*((-(1/2)*t*(t+1))+(1/2)*t*(t-1))) at h
      have qp : q*p 0=η*α/2*t := mul_assoc q (v 0) t ▸ congrArg (· * t) q0
      rw [qp]
      linear_combination h/2
    · change E z 2=q*p 1
      have h := data.2.1 0
      simp only [ite_true,show (Fin.castSucc ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) 0)).succ=2 by decide] at h
      change 2*E z 2=η*(2*α*0-β*((-(1/2)*t*(t+1))+(1/2)*t*(t-1))) at h
      have qp : q*p 1=η*β/2*t := mul_assoc q (v 1) t ▸ congrArg (· * t) q1
      rw [qp]
      linear_combination h/2
    · change E z 3=q*1
      rw [data.2.2]
      change η*r⁻¹*(-(1/2:ℂ)^2*(t-1)^2+0/2+3*((1/2)*t*(t-1))/4+(-(1/2)*t*(t+1))/4)=q*1
      dsimp only [q]
      ring
  have atOriginal : z=q • E.symm (quadricChartPoint 1 p) := by
    apply E.injective
    rw [map_smul,E.apply_symm_apply,relation]
  have xEq : x j=q*c (ρ j)*aeval p (a (ρ j)) := by
    have val := quadricChartCoordinateValue 1 e c E (ρ j) p
    have img : cubicCommonSpaceLift e c z (ρ j) = q*cubicCommonSpaceLift e c (E.symm (quadricChartPoint 1 p)) (ρ j) :=
      (congrArg (quadricLeftLinearCoordinate e c (ρ j)) atOriginal).trans (by rw [map_smul,smul_eq_mul]; rfl)
    rw [← value j,img,show aeval p (a (ρ j)) = _ from val]
    ring
  have trace : (quadricTangentTrace v (a (ρ j))).eval t=aeval p (a (ρ j)) := by
    change (Polynomial.aeval t : U →ₐ[ℂ] ℂ) (aeval _ (a (ρ j)))=aeval p (a (ρ j))
    rw [comp_aeval_apply]
    simp only [map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_self_apply,p]
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,trace]
  have evalVector : (tangentConicVector (Polynomial.C (1/2:ℂ)) (Polynomial.X:U) j).eval t=x j := by
    fin_cases j <;> simp [tangentConicVector,x]
  rw [evalVector,xEq]

set_option maxHeartbeats 1350000 in
private theorem tangentChartDenominatorLower (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (η r δ : ℂ) (ηn : η≠0) (rn : r≠0) (sq : δ^2=5)
    (coordinates : quadricTangentChartCoordinates ρ c E η r δ)
    (θ : V) (distinct : Function.Injective θ) (N L : A) (prim : IsRelPrime N L) :
    let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E
    (∀ i, (a i)^2∣N-C (θ i)*L) → 10≤ L.degreeOf 0+L.degreeOf 1 := by
  intro a root
  let v := tangentConicDirection r δ
  let q := -(η*r⁻¹)/4
  let t := quadricTangentTrace v
  have v0 : v 0≠0 := by
    change 2*r/((1-δ)/2)≠0
    refine div_ne_zero (mul_ne_zero (by norm_num) rn) (div_ne_zero ?_ (by norm_num))
    intro h
    have value : δ=1 := by linear_combination -h
    rw [value] at sq
    norm_num at sq
  have qn : q≠0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ηn (inv_ne_zero rn))) (by norm_num)
  have formula := tangentConicChartValues ρ c live E η r δ rn sq coordinates
  have unit (j : Fin 5) : IsUnit (Polynomial.C q*Polynomial.C (c (ρ j))) :=
    ((IsUnit.mk0 _ qn).map Polynomial.C).mul ((IsUnit.mk0 _ (live _)).map Polynomial.C)
  have onConic : t (a (ρ 3))=0 := by
    have h := formula 3
    change Polynomial.C q*Polynomial.C (c (ρ 3))*t (a (ρ 3))=0 at h
    exact (mul_eq_zero.mp h).resolve_left (unit _).ne_zero
  have left : (Polynomial.X-Polynomial.C (1:ℂ))^2∣t (a (ρ 0)) := by
    apply (unit 0).dvd_mul_left.mp
    rw [formula 0]
    change (Polynomial.X-Polynomial.C (1:ℂ))^2∣-(Polynomial.C (1/2:ℂ))^2*(Polynomial.X-1)^2
    rw [Polynomial.C_1]
    exact dvd_mul_left _ _
  have right : (Polynomial.X-Polynomial.C (-1:ℂ))^2∣t (a (ρ 1)) := by
    apply (unit 1).dvd_mul_left.mp
    rw [formula 1,Polynomial.C_neg,Polynomial.C_1,sub_neg_eq_add]
    exact dvd_mul_left _ _
  have middle : (Polynomial.X:U)∣t (a (ρ 2)) := by
    apply (unit 2).dvd_mul_left.mp
    rw [formula 2]
    change Polynomial.X∣-(Polynomial.C (1/2:ℂ))*Polynomial.X*(Polynomial.X+1)
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨bound,comparison⟩ := quadricTangentTraceDegreeLower θ distinct a N L prim root ρ v v0 onConic left right middle
  exact bound.trans comparison

set_option maxHeartbeats 1550000 in
/-- The actual tangent pencil has bidegree `(k,k)` for a generic member,
with `6 ≤ k` and `2k ≤ HG`. The denominator has total separate degree at least ten. -/
theorem quadricZeroFixedTangentTimeBounds {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a=⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (zero : ∀ i, branchTimeCoordinateLeft D z i=0)
    (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0) (relation : ∑ i,c i • D.a i=0)
    (adjacent : ∀ i j, i≠j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      (∀ i, σ (D.θ (ρ i))=D.θ (ρ (π i))) ∧ ∀ i, π (i+1)=π i+1 ∨ π (i+1)=π i-1)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w=aeval w F)
    (tangent : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))=0) :
    ∃ (E : W ≃ₗ[ℂ] W) (p : Fin 2 → K) (s : K) (N L : A) (k : ℕ),
      let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E
      (∀ w, quadricChartForm 1 (E w)=aeval w F) ∧
      AlgebraicIndependent ℂ p ∧ s≠0 ∧ L≠0 ∧ IsRelPrime N L ∧ aeval p N=D.n*aeval p L ∧
      (∀ i, aeval p (a i)=s*D.a i) ∧ (∀ i, (a i)^2∣N-C (D.θ i)*L) ∧
      (∀ j, max (N.degreeOf j) (L.degreeOf j)=k) ∧ 5≤L.degreeOf 0 ∧ 6≤k ∧ 2*k≤2*d 0+d 1 ∧
      ∃ η r δ : ℂ, η≠0 ∧ r≠0 ∧ δ^2=5 ∧ quadricTangentChartCoordinates ρ c E η r δ := by
  obtain ⟨E,σ,τ,p,s,N,L,chart,ind,sn,Ln,prim,time,actual,square,fix,coeff,swap0,swap1,η,r,δ,ηn,rn,sq,coords⟩ :=
    quadricZeroFixedTangentPencil D full degree bir mixed z zero ρ c live relation adjacent orbit F hom irr kernel Q form tangent
  have ⟨degN,degL⟩ := quadricPrimitiveTimeAxisDegrees σ τ D.n fix coeff p ind swap0 swap1 N L prim time
  let k := max (N.degreeOf 0) (L.degreeOf 0)
  have upper := quadricZeroFixedAffinePencilDegree D full mixed (quadricTangentCoordinateFrame ρ) c E p ind s
    N L Ln prim time actual square
  have lower := tangentChartDenominatorLower ρ c live E η r δ ηn rn sq coords D.θ D.distinct N L prim square
  rw [← degL] at lower
  rw [← degN,← degL] at upper
  have axis (j : Fin 2) : max (N.degreeOf j) (L.degreeOf j)=k := by
    fin_cases j
    · rfl
    · change max (N.degreeOf 1) (L.degreeOf 1)=k
      rw [← degN,← degL]
  have five : 5≤k := (by omega : 5≤L.degreeOf 0).trans (le_max_right ..)
  have excludesFive : k≠5 := by
    intro h
    obtain ⟨P₁,_⟩ := quadricTangentLiftPencil ρ c live E η r δ ηn rn sq coords (D.θ ∘ ρ) N L prim 5
      (by decide) (fun j => ((axis j).trans h).le) (fun j => square (ρ j))
    exact quadricTangentDegreeFiveImpossible (D.θ ∘ ρ) (D.distinct.comp ρ.injective) ⟨P₁⟩
  exact ⟨E,p,s,N,L,k,chart,ind,sn,Ln,prim,time,actual,square,axis,by omega,by omega,
    by simpa only [two_mul,one_mul] using upper,η,r,δ,ηn,rn,sq,coords⟩

/-- The actual primitive tangent pencil in bidegree `(6,6)` after
applying the large mixed-degree row. -/
structure QuadricTangentSmallPencil {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (c : V) (h : ℕ) where
  numbering : Equiv.Perm (Fin 5)
  chart : W ≃ₗ[ℂ] W
  point : Fin 2 → K
  scale : K
  numerator : A
  denominator : A
  degree : ℕ
  independent : AlgebraicIndependent ℂ point
  scaleLive : scale≠0
  denominatorLive : denominator≠0
  primitive : IsRelPrime numerator denominator
  time : aeval point numerator=D.n*aeval point denominator
  original : ∀ i, aeval point (quadricChartCoordinate 1 (quadricTangentCoordinateFrame numbering) c chart i)=scale*D.a i
  rootSquares : ∀ i, (quadricChartCoordinate 1 (quadricTangentCoordinateFrame numbering) c chart i)^2∣
    numerator-C (D.θ i)*denominator
  axisDegree : ∀ j, max (numerator.degreeOf j) (denominator.degreeOf j)=degree
  degreeSix : degree=6
  mixedLower : 2*degree≤4+h
  normalizedChart : ∃ η r δ : ℂ,
    η≠0 ∧ r≠0 ∧ δ^2=5 ∧ quadricTangentChartCoordinates numbering c chart η r δ

/-- The remaining pencil restricts to all five conics through one lift
whose evaluations agree with the original affine numerator and denominator. -/
theorem quadricTangentSmallPencilLift {K : Type} [Field K] [Algebra ℂ K] {D : Branch K} {c : V} {h : ℕ}
    (m : QuadricTangentSmallPencil D c h) (live : ∀ i,c i≠0) :
    ∃ P₁ : QuadricTangentHomogeneousPencil (D.θ ∘ m.numbering) 6, ∀ p : Fin 2 → ℂ,
      let x := quadricTangentNormalize m.numbering c (m.chart.symm (quadricAffineSegrePoint p))
      aeval x P₁.numerator=aeval p m.numerator ∧ aeval x P₁.denominator=aeval p m.denominator := by
  obtain ⟨η,r,δ,ηn,rn,sq,coordinates⟩ := m.normalizedChart
  exact quadricTangentLiftPencil m.numbering c live m.chart η r δ ηn rn sq coordinates
    (D.θ ∘ m.numbering) m.numerator m.denominator m.primitive 6 (by decide)
    (fun j => ((m.axisDegree j).trans m.degreeSix).le) (fun j => m.rootSquares (m.numbering j))

end
end SquareFreeQuintic
