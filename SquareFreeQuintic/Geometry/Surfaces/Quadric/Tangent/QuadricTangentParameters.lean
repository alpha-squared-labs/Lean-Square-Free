/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentDescent
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import Mathlib.Tactic

/-! A common polynomial chart on which descent exchanges the two rulings. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

private def rulingSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def tangentRulingFactor {R : Type*} [CommRing R]
    (α β : R) (x : Fin 5 → R) (j : Fin 2) : R :=
  if j=0 then 2*α*x 3-β*(x 2+x 4) else 2*β*x 3-α*(x 2+x 4)

private theorem mapRulingFactor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (α β : R) (x : Fin 5 → R) (j : Fin 2) :
    f (tangentRulingFactor α β x j) = tangentRulingFactor (f α) (f β) (fun i => f (x i)) j := by
  fin_cases j <;> simp [tangentRulingFactor,map_ofNat]

private theorem scaleRulingFactor {R : Type*} [CommRing R]
    (s α β : R) (x : Fin 5 → R) (j : Fin 2) :
    tangentRulingFactor α β (fun i => s*x i) j = s*tangentRulingFactor α β x j := by
  fin_cases j <;> simp [tangentRulingFactor] <;> ring

/-- The four homogeneous coordinates of the reciprocal Segre chart. -/
def quadricTangentChartCoordinates (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (η r δ : ℂ) : Prop :=
  ∀ z, let x (i : Fin 5) := c (ρ i)*cubicCommonSpaceLift (quadricTangentCoordinateFrame ρ) c z (ρ i)
    E z 0=η*r*(x 4-x 2) ∧
    (∀ j : Fin 2, 2*E z (Fin.castSucc ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) j)).succ=
      η*(if j=0 then 2*((1+δ)/2)*x 3-((1-δ)/2)*(x 2+x 4)
        else 2*((1-δ)/2)*x 3-((1+δ)/2)*(x 2+x 4))) ∧
    E z 3=η*r⁻¹*(x 0+x 3/2+3*x 4/4+x 2/4)

private def reciprocalScale (r : ℂˣ) : W ≃ₗ[ℂ] W :=
  LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit ((![r,1,1,r⁻¹] : Fin 4 → ℂˣ) j)

private theorem reciprocalScaleValues (r : ℂˣ) (w : W) :
    reciprocalScale r w = ![(r:ℂ)*w 0,w 1,w 2,(r:ℂ)⁻¹*w 3] := by
  funext j
  fin_cases j
  · rfl
  · change (1:ℂ)*w 1=w 1
    exact one_mul _
  · change (1:ℂ)*w 2=w 2
    exact one_mul _
  · change ((r⁻¹:ℂˣ):ℂ)*w 3=(r:ℂ)⁻¹*w 3
    simp

set_option maxHeartbeats 1400000 in
private theorem tangentReciprocalCoordinates {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (adjacent : ∀ i j, i ≠ j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (Q : QuadraticForm ℂ W)
    (model : ∀ a : V, (∑ k,c k*a k=0) →
      (fibreCentreOnProjectedSurface D.a a ↔ Q (a ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))=0))
    (tangent : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))=0)
    (δ r : ℂ) (sq : δ^2=5) (δn : δ≠0) (rn : r≠0) :
    ∃ (η : ℂ) (E : W ≃ₗ[ℂ] W), η≠0 ∧ (∀ z, quadricChartForm 1 (E z)=Q z) ∧
      quadricTangentChartCoordinates ρ c E η r δ := by
  let e := quadricTangentCoordinateFrame ρ
  let α := (1+δ)/2
  let β := (1-δ)/2
  obtain ⟨v,vn,entry⟩ := quadricOccupiedCentrePolarForm D c live ρ e adjacent Q model tangent
  obtain ⟨η,power⟩ := IsAlgClosed.exists_pow_nat_eq v zero_lt_two
  have ηn : η≠0 := fun h => vn (by rw [← power,h]; norm_num)
  have apart : α≠β := fun h => δn (by dsimp only [α,β] at h; linear_combination h)
  let T := tangentPrefixEquiv ρ c live
  let S := tangentSegreEquiv 1 α β one_ne_zero apart
  let R : W ≃ₗ[ℂ] W := LinearEquiv.funCongrLeft ℂ ℂ Fin.revPerm
  let H := segreShearEquiv (-β/2) (-α/2)
  let M := reciprocalScale (Units.mk0 r rn)
  let E := ((((T.trans S).trans R).trans H).trans M).trans (LinearEquiv.smulOfUnit (Units.mk0 η ηn))
  refine ⟨η,E,ηn,fun z => ?_,?_⟩
  · let w := S (T z)
    have reverse : R w = ![w 3,w 2,w 1,w 0] := by funext i; fin_cases i <;> rfl
    have form : quadricChartForm 1 (E z) = η^2*quadricChartForm 1 w := by
      change quadricChartForm 1 (η • M (H (R w))) = _
      rw [show M (H (R w)) = _ from reciprocalScaleValues (Units.mk0 r rn) _]
      change (η*(r*H (R w) 0))*(η*(r⁻¹*H (R w) 3))-(η*H (R w) 1)*(η*H (R w) 2)=
        η^2*(w 0*w 3-w 1*w 2)
      rw [reverse]
      change (η*(r*w 3))*(η*(r⁻¹*(w 0-(-α/2)*w 1-(-β/2)*w 2+(-β/2)*(-α/2)*w 3))) -
        (η*(w 2-(-α/2)*w 3))*(η*(w 1-(-β/2)*w 3)) = _
      field_simp [rn]
      ring
    rw [form,power,show w=tangentSegreValues 1 α β (T z) from rfl,tangentSegreEquation 1 δ sq,one_mul]
    exact (tangentPolarCoordinates ρ c live Q v entry z).symm
  · intro z x
    let w := T z
    have before (i : Fin 4) : x i.castSucc=c (ρ i.castSucc)*z i := by
      have eq := congrFun (cubicCommonSpaceLiftProjection e c z) i
      change cubicCommonSpaceLift e c z (cubicCommonPlaneCoordinates e i)=z i at eq
      rw [tangentFrameRetains ρ i] at eq
      change c (ρ i.castSucc)*cubicCommonSpaceLift e c z (ρ i.castSucc)=_
      rw [eq]
    have sum : ∑ i,x i=0 := by
      rw [show (∑ i,x i)=∑ i,c i*cubicCommonSpaceLift e c z i from
        Equiv.sum_comp ρ (fun i => c i*cubicCommonSpaceLift e c z i)]
      simpa using cubicCommonSpaceLiftRelation e c (live (e 3)) z
    have expanded : w = ![x 0,x 0+x 1,x 0+x 1+x 2,x 0+x 1+x 2+x 3] := by
      have coord (i : Fin 4) : c (ρ i.castSucc)*z i=x i.castSucc := (before i).symm
      change tangentPrefix (fun i => c (ρ i.castSucc)*z i)=_
      simp_rw [coord]
      rfl
    have diff2 : w 2=w 3-x 3 := by
      rw [expanded]
      change x 0+x 1+x 2=(x 0+x 1+x 2+x 3)-x 3
      ring
    have height : w 1-w 2-w 3=x 4-x 2 := by
      rw [Fin.sum_univ_five] at sum
      rw [expanded]
      change x 0+x 1-(x 0+x 1+x 2)-(x 0+x 1+x 2+x 3)=x 4-x 2
      linear_combination -sum
    have last : w 3 = -x 4 := by
      rw [Fin.sum_univ_five] at sum
      rw [expanded]
      change x 0+x 1+x 2+x 3= -x 4
      linear_combination sum
    have add : α+β=1 := by dsimp only [α,β]; ring
    refine ⟨?_,fun j => ?_,?_⟩
    · change η*(r*(w 1-w 2-w 3))=η*r*(x 4-x 2)
      rw [height,mul_assoc]
    · fin_cases j
      · change 2*(η*M (H (R (S w))) 2)=η*(2*α*x 3-β*(x 2+x 4))
        rw [show M (H (R (S w))) = _ from reciprocalScaleValues (Units.mk0 r rn) _]
        change 2*(η*(1*(w 3-α*w 2)-(-β/2)*(w 1-w 2-w 3)))=η*(2*α*x 3-β*(x 2+x 4))
        rw [height,diff2,last]
        linear_combination -(2*η*x 4)*add
      · change 2*(η*M (H (R (S w))) 1)=η*(2*β*x 3-α*(x 2+x 4))
        rw [show M (H (R (S w))) = _ from reciprocalScaleValues (Units.mk0 r rn) _]
        change 2*(η*(w 3-β*w 2-(-α/2)*(w 1-w 2-w 3)))=η*(2*β*x 3-α*(x 2+x 4))
        rw [height,diff2,last]
        linear_combination -(2*η*x 4)*add
    · change η*M (H (R (S w))) 3=η*r⁻¹*(x 0+x 3/2+3*x 4/4+x 2/4)
      rw [show M (H (R (S w))) = _ from reciprocalScaleValues (Units.mk0 r rn) _]
      change η*(r⁻¹*(1*(w 0+w 2-w 3)-(-α/2)*(1*(w 3-α*w 2)) -
        (-β/2)*(w 3-β*w 2)+(-β/2)*(-α/2)*(w 1-w 2-w 3)))=_
      have first : w 0=x 0 := by rw [expanded]; rfl
      rw [height,diff2,last,first]
      dsimp only [α,β]
      linear_combination (η*r⁻¹*(3*x 4+4*x 3+x 2)/16)*sq

set_option maxHeartbeats 1500000 in
private theorem tangentParametersFromCoordinates {K : Type} [Field K] [Algebra ℂ K]
    (D : Branch K) (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (η r α β : ℂ) (ηn : η≠0)
    (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p) (s : K) (sn : s≠0)
    (height : ∀ z, let e := quadricTangentCoordinateFrame ρ
      let x (i : Fin 5) := c (ρ i)*cubicCommonSpaceLift e c z (ρ i)
      E z 0=η*r*(x 4-x 2))
    (factor : ∀ z, let e := quadricTangentCoordinateFrame ρ
      let x (i : Fin 5) := c (ρ i)*cubicCommonSpaceLift e c z (ρ i)
      ∀ j : Fin 2, 2*E z (Fin.castSucc (rulingSwap j)).succ=η*tangentRulingFactor α β x j)
    (actual : ∀ i, aeval p (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E i)=s*D.a i) :
    let x := quadricPentagonCoordinate D ρ c
    let b := algebraMap ℂ K
    ∀ j, tangentRulingFactor (b α) (b β) x j ≠ 0 ∧
      p j=2*(b r*(x 4-x 2))/tangentRulingFactor (b α) (b β) x j := by
  intro x b j
  let e := quadricTangentCoordinateFrame ρ
  let a := quadricChartCoordinate 1 e c E
  let u (i : Fin 5) := C (c (ρ i))*a (ρ i)
  have atChart (v : Fin 2 → ℂ) (i : Fin 5) :
      aeval v (u i) = c (ρ i)*cubicCommonSpaceLift e c (E.symm (quadricChartPoint 1 v)) (ρ i) := by
    simp only [u,map_mul,aeval_C,Algebra.algebraMap_self_apply,a,quadricChartCoordinateValue]
  have hEq : C η*C r*(u 4-u 2) = X 0*X 1 := by
    apply MvPolynomial.funext
    intro v
    rw [← aeval_eq_eval]
    simp only [map_mul,map_sub,aeval_C,Algebra.algebraMap_self_apply,atChart,aeval_X]
    have h := height (E.symm (quadricChartPoint 1 v))
    rw [E.apply_symm_apply] at h
    exact h.symm
  have fEq (k : Fin 2) : C η*tangentRulingFactor (C α) (C β) u k=2*X (rulingSwap k) := by
    apply MvPolynomial.funext
    intro v
    rw [← aeval_eq_eval]
    have mapped : aeval v (tangentRulingFactor (C α) (C β) u k)=
        tangentRulingFactor (aeval v (C α : A)) (aeval v (C β : A)) (fun i => aeval v (u i)) k :=
      mapRulingFactor (aeval v : A →ₐ[ℂ] ℂ).toRingHom _ _ _ _
    simp only [map_mul,map_ofNat,mapped,aeval_C,Algebra.algebraMap_self_apply,aeval_X,atChart]
    have h := factor (E.symm (quadricChartPoint 1 v)) k
    rw [E.apply_symm_apply] at h
    fin_cases k <;> exact h.symm
  have atActual (i : Fin 5) : aeval p (u i)=s*x i := by
    simp only [u,map_mul,aeval_C,a,e,actual,x,quadricPentagonCoordinate]
    ring
  let χ := b η*s
  have χn : χ≠0 := mul_ne_zero ((map_ne_zero b).mpr ηn) sn
  have hVal : χ*(b r*(x 4-x 2)) = p 0*p 1 := by
    have h := congrArg (aeval p) hEq
    simp only [map_mul,map_sub,aeval_C,atActual,aeval_X] at h
    change (b η*b r)*(s*x 4-s*x 2)=p 0*p 1 at h
    linear_combination h
  have fVal : χ*tangentRulingFactor (b α) (b β) x j=2*p (rulingSwap j) := by
    have h := congrArg (aeval p) (fEq j)
    have mapped : aeval p (tangentRulingFactor (C α) (C β) u j)=
        tangentRulingFactor (aeval p (C α : A)) (aeval p (C β : A)) (fun i => aeval p (u i)) j :=
      mapRulingFactor (aeval p : A →ₐ[ℂ] K).toRingHom _ _ _ _
    simp only [map_mul,map_ofNat,mapped,aeval_C,atActual,aeval_X,scaleRulingFactor] at h
    simpa only [χ,mul_assoc] using h
  have pLive (k : Fin 2) : p k≠0 := fun dead => (X_ne_zero k) (ind (by rw [aeval_X,dead,map_zero]))
  have live : tangentRulingFactor (b α) (b β) x j≠0 := by
    intro dead
    rw [dead,mul_zero] at fVal
    have two : (2:K)≠0 := by
      simpa only [map_ofNat] using (map_ne_zero b).mpr (by norm_num : (2:ℂ)≠0)
    exact mul_ne_zero two (pLive _) fVal.symm
  refine ⟨live,(eq_div_iff live).mpr (mul_left_cancel₀ χn ?_)⟩
  rw [show χ*(p j*tangentRulingFactor (b α) (b β) x j)=
    (χ*tangentRulingFactor (b α) (b β) x j)*p j by ring,fVal]
  have prod : p (rulingSwap j)*p j=p 0*p 1 := by
    fin_cases j
    · exact mul_comm _ _
    · rfl
  rw [mul_assoc,prod,← hVal]
  ring

set_option maxHeartbeats 1650000 in
/-- In the actual zero-fixed-part pencil on the tangent quadric one may
choose affine Segre parameters which the descended automorphism swaps.
The time function is fixed by the same automorphism. -/
theorem quadricZeroFixedTangentPencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a=⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (zero : ∀ i, branchTimeCoordinateLeft D z i=0)
    (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0) (relation : ∑ i,c i • D.a i=0)
    (adjacent : ∀ i j, i≠j →
      (fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ j)) ↔ j=i+1 ∨ i=j+1))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      (∀ i, σ (D.θ (ρ i))=D.θ (ρ (π i))) ∧
      ∀ i, π (i+1)=π i+1 ∨ π (i+1)=π i-1)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ)) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ w, Q w=aeval w F)
    (tangent : ∀ i : Fin 5, Q.polarBilin
      (quadricLeftCentre c (ρ i) (ρ (i+1)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))
      (quadricLeftCentre c (ρ (i+1)) (ρ (i+3)) ∘ cubicCommonPlaneCoordinates (quadricTangentCoordinateFrame ρ))=0) :
    ∃ (E : W ≃ₗ[ℂ] W) (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K)
      (p : Fin 2 → K) (s : K) (N L : A),
      let a := quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E
      (∀ w, quadricChartForm 1 (E w)=aeval w F) ∧
      AlgebraicIndependent ℂ p ∧ s≠0 ∧ L≠0 ∧ IsRelPrime N L ∧ aeval p N=D.n*aeval p L ∧
      (∀ i, aeval p (a i)=s*D.a i) ∧ (∀ i, (a i)^2 ∣ N-C (D.θ i)*L) ∧
      τ D.n=D.n ∧ (∀ w, τ (algebraMap ℂ K w)=algebraMap ℂ K (σ w)) ∧
      τ (p 0)=p 1 ∧ τ (p 1)=p 0 ∧
      ∃ η r δ : ℂ, η≠0 ∧ r≠0 ∧ δ^2=5 ∧ quadricTangentChartCoordinates ρ c E η r δ := by
  let e := quadricTangentCoordinateFrame ρ
  have pointModel (v : V) (sum : ∑ i,c i*v i=0) :
      fibreCentreOnProjectedSurface D.a v ↔ Q (v ∘ cubicCommonPlaneCoordinates e)=0 := by
    rw [form]
    exact surfaceThreeSpaceChartEquation D e c (live _) relation F hom kernel v (by simpa using sum)
  obtain ⟨δ,σ,π,sq,δn,flip,root,stabilizes⟩ := quadricTangentEdgeConjugation D ρ orbit
  have occupied (i : Fin 5) : fibreCentreOnProjectedSurface D.a (quadricLeftCentre c (ρ i) (ρ (i+1))) :=
    (adjacent i (i+1) (by simp)).mpr (Or.inl rfl)
  obtain ⟨τ,μ,μn,fix,coeff,carry⟩ := quadricPentagonCoordinateAction D ρ c live relation occupied σ π root
  classical
  let r : ℂ := if ∀ i, π i=i then 1 else δ
  have rn : r≠0 := by
    dsimp only [r]
    split
    · exact one_ne_zero
    · exact δn
  obtain ⟨η,E,ηn,chart,coordinates⟩ :=
    tangentReciprocalCoordinates D ρ c live adjacent Q pointModel tangent δ r sq δn rn
  obtain ⟨p,s,N,L,ind,_,sn,Ln,prim,time,actual,_,_,square⟩ := quadricZeroFixedPencilOnChart
    D full degree bir mixed z zero 1 e c live relation F hom irr kernel Q form E chart
  let α := (1+δ)/2
  let β := (1-δ)/2
  let b := algebraMap ℂ K
  let x := quadricPentagonCoordinate D ρ c
  have αβ : σ α=β := by simp [α,β,map_div₀,map_ofNat,flip,sub_eq_add_neg]
  have βα : σ β=α := by simp [α,β,map_div₀,map_ofNat,flip,sub_neg_eq_add]
  have frac := tangentParametersFromCoordinates D ρ c E η r α β ηn p ind s sn
    (fun w => (coordinates w).1) (fun w => (coordinates w).2.1) actual
  have three : π 3=3 := by
    rcases stabilizes with id | refl
    · exact id 3
    · exact (refl 3).trans (by decide)
  have side : (π 2=2 ∧ π 4=4) ∨ (π 2=4 ∧ π 4=2) := by
    rcases stabilizes with id | refl
    · exact Or.inl ⟨id 2,id 4⟩
    · exact Or.inr ⟨(refl 2).trans (by decide),(refl 4).trans (by decide)⟩
  have add : τ (x 2+x 4)=μ*(x 2+x 4) := by
    rw [map_add,carry,carry]
    rcases side with ⟨first,last⟩ | ⟨first,last⟩ <;> rw [first,last] <;> ring
  have height : τ (b r*(x 4-x 2))=μ*(b r*(x 4-x 2)) := by
    rw [map_mul,coeff,map_sub,carry,carry]
    by_cases id : ∀ i, π i=i
    · rw [id 2,id 4,show r=1 from ite_eq_left id,map_one,map_one]
      ring
    · have refl := stabilizes.resolve_left id
      rw [show π 2=4 from (refl 2).trans (by decide),show π 4=2 from (refl 4).trans (by decide),
        show r=δ from ite_eq_right id,flip,map_neg]
      ring
  have factor (j : Fin 2) :
      τ (tangentRulingFactor (b α) (b β) x j) = μ*tangentRulingFactor (b α) (b β) x (rulingSwap j) := by
    have mid : τ (x 3)=μ*x 3 := by rw [show τ (x 3)=μ*x (π 3) from carry 3,three]
    fin_cases j
    · change τ (2*b α*x 3-b β*(x 2+x 4))=μ*(2*b β*x 3-b α*(x 2+x 4))
      rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,coeff,coeff,αβ,βα,mid,add]
      ring
    · change τ (2*b β*x 3-b α*(x 2+x 4))=μ*(2*b α*x 3-b β*(x 2+x 4))
      rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,coeff,coeff,αβ,βα,mid,add]
      ring
  have exchange (j : Fin 2) : τ (p j)=p (rulingSwap j) := by
    rw [(frac j).2,map_div₀,map_mul,map_ofNat,height,factor,(frac (rulingSwap j)).2]
    rw [← mul_left_comm μ 2,mul_div_mul_left _ _ μn]
  exact ⟨E,σ,τ,p,s,N,L,fun w => (chart w).trans (form w),ind,sn,Ln,prim,time,actual,square,
    fix,coeff,exchange 0,exchange 1,η,r,δ,ηn,rn,sq,coordinates⟩

end
end SquareFreeQuintic
