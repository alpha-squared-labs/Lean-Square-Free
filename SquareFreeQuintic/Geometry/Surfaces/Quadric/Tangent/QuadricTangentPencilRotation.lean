/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentAffineSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConic
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricOccupiedCentres
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineRelPrimeCoordinates
import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentDescent
import Mathlib.Tactic

/-! A change of root numbering acts on the same primitive time pencil. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset MvPolynomial Fin.NatCast
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "V" => Fin 5 → ℂ

private def rotateSection (σ : ℂ ≃ₐ[ℚ] ℂ) (r : Fin 5) (F : B) : B :=
  rename (Equiv.addRight r) (MvPolynomial.map σ.toRingHom F)

private theorem rotateSectionEval {K : Type} [Field K] [Algebra ℂ K]
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (coeff : ∀ z,τ (algebraMap ℂ K z)=algebraMap ℂ K (σ z))
    (r : Fin 5) (x y : Fin 5 → K) (coord : ∀ j,τ (x j)=y (j+r)) (F : B) :
    τ (aeval x F)=aeval y (rotateSection σ r F) := by
  rw [rotateSection,aeval_rename,←show (fun j => τ (x j))=y ∘ Equiv.addRight r from funext coord]
  exact map_aeval_eq_aeval_map σ.toRingHom τ.toRingHom
    (RingHom.ext fun j => (coeff j).symm) F x

private theorem tangentPrimitiveFractions (N L N' L' : A) (primitive : IsRelPrime N L) (ln : L≠0)
    (ln' : L'≠0) (eq : N'*L=N*L')
    (axis : ∀ j, max (N.degreeOf j) (L.degreeOf j)=6)
    (cap : ∀ j, N'.degreeOf j≤6 ∧ L'.degreeOf j≤6) :
    ∃ u : ℂ, u≠0 ∧ L'=C u*L := by
  have div : L∣L' := primitive.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left L N')
  obtain ⟨Q,l'⟩ := div
  have qn : Q≠0 := fun h => ln' (by rw [l',h,mul_zero])
  have n' : N'=N*Q := by
    apply mul_right_cancel₀ ln
    rw [eq,l']
    ring
  have zeros (j : Fin 2) : Q.degreeOf j=0 := by
    have leL := (cap j).2
    rw [l',degreeOf_mul_eq ln qn] at leL
    by_cases nn : N=0
    · have ax := axis j
      rw [nn,degreeOf_zero,zero_max] at ax
      rw [ax] at leL
      omega
    · have leN := (cap j).1
      rw [n',degreeOf_mul_eq nn qn] at leN
      have split := max_choice (N.degreeOf j) (L.degreeOf j)
      rw [axis j] at split
      omega
  have qZero : Q.totalDegree=0 := (isUnit_iff_totalDegree_of_isReduced.mp (unitOfZeroAxisDegrees Q qn zeros)).2
  have eqC := totalDegree_eq_zero_iff_eq_C.mp qZero
  exact ⟨Q.coeff 0,fun h => qn (by rw [eqC,h,C_0]),
    l'.trans ((congrArg (L*·) eqC).trans (mul_comm ..))⟩

set_option maxHeartbeats 1600000 in
private theorem tangentRotatedDenominator {K : Type} [Field K] [Algebra ℂ K] {D : Branch K} {c : V} {h : ℕ}
    (m : QuadricTangentSmallPencil D c h) (live : ∀ j,c j≠0)
    (P₁ : QuadricTangentHomogeneousPencil (D.θ ∘ m.numbering) 6)
    (agreement : ∀ q : Fin 2 → ℂ,
      let x := quadricTangentNormalize m.numbering c (m.chart.symm (quadricAffineSegrePoint q))
      aeval x P₁.numerator=aeval q m.numerator ∧ aeval x P₁.denominator=aeval q m.denominator)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (τ : K ≃+* K) (r : Fin 5) (v : K) (vn : v≠0) (fix : τ D.n=D.n)
    (coeff : ∀ z,τ (algebraMap ℂ K z)=algebraMap ℂ K (σ z))
    (carry : ∀ j,τ (quadricPentagonCoordinate D m.numbering c j)=v*quadricPentagonCoordinate D m.numbering c (j+r)) :
    ∃ u : ℂ, u≠0 ∧ ∀ x : V, (∑ j,x j)=0 → quadricTangentNormalizedForm x=0 →
      aeval x (rotateSection σ r P₁.denominator)=u*aeval x P₁.denominator := by
  let f := quadricTangentAffineSection m.numbering c m.chart
  let x := quadricPentagonCoordinate D m.numbering c
  have agrees : f P₁.numerator=m.numerator ∧ f P₁.denominator=m.denominator := by
    constructor <;> apply MvPolynomial.funext <;> intro q <;>
      simp only [←aeval_eq_eval,f,tangentAffineSectionEval]
    · exact (agreement q).1
    · exact (agreement q).2
  have evalF {F : B} (hom : F.IsHomogeneous 6) : aeval m.point (f F)=m.scale^6*aeval x F := by
    change aeval m.point (aeval _ F)=_
    rw [comp_aeval_apply]
    have actual (j : Fin 5) :
        aeval m.point (C (c (m.numbering j))*quadricChartCoordinate 1
          (quadricTangentCoordinateFrame m.numbering) c m.chart (m.numbering j))=(m.scale • x) j := by
      rw [map_mul,m.original,aeval_C]
      change algebraMap ℂ K (c (m.numbering j))*(m.scale*D.a (m.numbering j))=
        m.scale*(algebraMap ℂ K (c (m.numbering j))*D.a (m.numbering j))
      ring
    rw [funext actual,hom.aeval_smul_of_algebra,smul_eq_mul]
  have moved {F : B} (hom : F.IsHomogeneous 6) : (rotateSection σ r F).IsHomogeneous 6 :=
    (hom.map σ.toRingHom).rename_isHomogeneous
  have evalMoved {F : B} (hom : F.IsHomogeneous 6) :
      v^6*aeval m.point (f (rotateSection σ r F))=m.scale^6*τ (aeval x F) := by
    rw [evalF (moved hom),rotateSectionEval σ τ coeff r x (v • x) carry,
      (moved hom).aeval_smul_of_algebra,smul_eq_mul]
    ring
  let N' := f (rotateSection σ r P₁.numerator)
  let L' := f (rotateSection σ r P₁.denominator)
  have den := evalMoved P₁.denominatorHom
  have num := evalMoved P₁.numeratorHom
  have kn : aeval x P₁.denominator≠0 := by
    intro zero
    have e := evalF P₁.denominatorHom
    rw [agrees.2,zero,mul_zero] at e
    exact m.denominatorLive (m.independent (e.trans (map_zero _).symm))
  have ln' : L'≠0 := by
    intro zero
    change v^6*aeval m.point L'=m.scale^6*τ (aeval x P₁.denominator) at den
    rw [zero,map_zero,mul_zero] at den
    exact (mul_ne_zero (pow_ne_zero _ m.scaleLive) ((map_ne_zero_iff _ τ.injective).mpr kn)) den.symm
  have t : aeval x P₁.numerator=D.n*aeval x P₁.denominator := by
    apply (mul_right_inj' (pow_ne_zero _ m.scaleLive)).mp
    calc
      _ = aeval m.point (f P₁.numerator) := (evalF P₁.numeratorHom).symm
      _ = D.n*aeval m.point (f P₁.denominator) := by rw [agrees.1,agrees.2,m.time]
      _ = _ := by rw [evalF P₁.denominatorHom]; ring
  have ratio : aeval m.point N'=D.n*aeval m.point L' := by
    apply (mul_right_inj' (pow_ne_zero _ vn)).mp
    change v^6*aeval m.point N'=v^6*(D.n*aeval m.point L')
    calc
      _ = m.scale^6*τ (aeval x P₁.numerator) := num
      _ = D.n*(m.scale^6*τ (aeval x P₁.denominator)) := by rw [t,map_mul,fix]; ring
      _ = _ := by rw [←den]; ring
  have eq : N'*m.denominator=m.numerator*L' := by
    apply m.independent
    rw [map_mul,map_mul,ratio,m.time]
    ring
  have axis (j : Fin 2) : max (m.numerator.degreeOf j) (m.denominator.degreeOf j)=6 :=
    (m.axisDegree j).trans m.degreeSix
  have cap (j : Fin 2) : N'.degreeOf j≤6 ∧ L'.degreeOf j≤6 :=
    ⟨tangentAffineSectionDegree m.numbering c m.chart (moved P₁.numeratorHom) j,
      tangentAffineSectionDegree m.numbering c m.chart (moved P₁.denominatorHom) j⟩
  obtain ⟨u,un,ul⟩ := tangentPrimitiveFractions _ _ _ _ m.primitive m.denominatorLive ln' eq axis cap
  refine ⟨u,un,fun y sy fy => ?_⟩
  let H := rotateSection σ r P₁.denominator-C u*P₁.denominator
  have hH : H.IsHomogeneous 6 := (moved P₁.denominatorHom).sub
    ((isHomogeneous_C (Fin 5) u).mul P₁.denominatorHom)
  have zero : f H=0 := by
    rw [show H=rotateSection σ r P₁.denominator-C u*P₁.denominator from rfl,map_sub,map_mul,
      show f (C u)=C u from f.commutes u,agrees.2,show f (rotateSection σ r P₁.denominator)=L' from rfl,ul,sub_self]
  obtain ⟨η,t₀,δ,_,tn,sq,coords⟩ := m.normalizedChart
  have hy := tangentAffineSectionZero m.numbering c live m.chart (η^2/2)
    (quadricTangentNormalizedDeterminant m.numbering c live m.chart η t₀ δ tn sq coords) hH zero y sy fy
  rw [show H=rotateSection σ r P₁.denominator-C u*P₁.denominator from rfl,map_sub,map_mul,aeval_C,
    Algebra.algebraMap_self_apply] at hy
  exact sub_eq_zero.mp hy

private theorem rotateConicRestriction (σ : ℂ ≃ₐ[ℚ] ℂ) (r i : Fin 5) (F : B) :
    quadricTangentConicRestriction (i+r) (rotateSection σ r F)=
      (quadricTangentConicRestriction i F).map σ.toRingHom := by
  apply Polynomial.funext
  intro t
  obtain ⟨s,rfl⟩ := σ.surjective t
  rw [quadricTangentConicRestrictionValue,show σ s=σ.toRingHom s from rfl,
    Polynomial.eval_map_apply,quadricTangentConicRestrictionValue]
  symm
  apply rotateSectionEval σ σ.toRingEquiv (by intro z; simp) r
  intro j
  have rotated := congrFun (tangentConicVectorMap σ.toRingHom i s ((1-s)*(1/2:ℂ))) j
  simp only [Function.comp_apply,map_mul,map_sub,map_one,map_div₀,map_ofNat] at rotated
  change σ.toRingHom (quadricTangentConicVector i s ((1-s)*(1/2:ℂ)) j) =
    quadricTangentConicVector (i+r) (σ.toRingHom s) ((1-σ.toRingHom s)*(1/2:ℂ)) (j+r)
  rw [rotated]
  change quadricTangentConicBase (σ s) ((1-σ s)*(1/2)) (j+(3-i)) =
    quadricTangentConicBase (σ s) ((1-σ s)*(1/2)) (j+r+(3-(i+r)))
  rw [show j+r+(3-(i+r))=j+(3-i) by abel]

set_option maxHeartbeats 1350000 in
/-- At any of the three rational centre parameters the order of the
denominator is independent of the coordinate conic. The conjugated
pencil agrees up to a nonzero scalar by primitivity and the two degrees. -/
theorem quadricTangentPencilCentreOrdersConstant {K : Type} [Field K] [Algebra ℂ K] {D : Branch K} {c : V} {h : ℕ}
    (m : QuadricTangentSmallPencil D c h) (live : ∀ j,c j≠0)
    (relation : ∑ j,c j • D.a j=0)
    (occupied : ∀ i, fibreCentreOnProjectedSurface D.a
      (quadricLeftCentre c (m.numbering i) (m.numbering (i+1))))
    (orbit : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm (Fin 5),
      (∀ i, σ (D.θ (m.numbering i))=D.θ (m.numbering (π i))) ∧ ∀ i, π (i+1)=π i+1 ∨ π (i+1)=π i-1)
    (P₁ : QuadricTangentHomogeneousPencil (D.θ ∘ m.numbering) 6)
    (agreement : ∀ q : Fin 2 → ℂ,
      let x := quadricTangentNormalize m.numbering c (m.chart.symm (quadricAffineSegrePoint q))
      aeval x P₁.numerator=aeval q m.numerator ∧ aeval x P₁.denominator=aeval q m.denominator) :
    ∀ (t : ℚ) (i j : Fin 5),
      (quadricTangentConicRestriction i P₁.denominator).rootMultiplicity (t:ℂ)=
        (quadricTangentConicRestriction j P₁.denominator).rootMultiplicity (t:ℂ) := by
  obtain ⟨ρ₀,σ,_,_,shift,_,_,action⟩ := branchFiveCycle D
  obtain ⟨π,root,adj⟩ := orbit σ
  have free (i : Fin 5) : π i≠i := by
    intro e
    obtain ⟨a,ha⟩ := ρ₀.surjective (m.numbering i)
    have v := (root i).trans (congrArg (D.θ ∘ m.numbering) e)
    change σ (D.θ (m.numbering i))=D.θ (m.numbering i) at v
    rw [←ha,(action _).1,shift] at v
    exact (show a+1≠a by fin_cases a <;> decide) (ρ₀.injective (D.distinct v))
  obtain ⟨r,rn,translate⟩ := pentagonFixedFreeRotation π free adj
  obtain ⟨τ,v,vn,fix,coeff,carry⟩ :=
    quadricPentagonCoordinateAction D m.numbering c live relation occupied σ π root
  obtain ⟨u,un,eq⟩ := tangentRotatedDenominator m live P₁ agreement σ τ r v vn fix coeff
    (fun j => by simpa only [translate] using carry j)
  let g (i : Fin 5) := quadricTangentConicRestriction i P₁.denominator
  have pack (i : Fin 5) : (g i).map σ.toRingHom=Polynomial.C u*g (i+r) := by
    rw [←rotateConicRestriction σ r i P₁.denominator]
    apply Polynomial.funext
    intro z
    rw [quadricTangentConicRestrictionValue,Polynomial.eval_mul,Polynomial.eval_C,quadricTangentConicRestrictionValue]
    have h := quadricTangentConicOn (i+r) z ((1-z)*(1/2:ℂ))
    exact eq _ h.1 h.2.1
  intro t i j
  have step (i : Fin 5) : (g i).rootMultiplicity (t:ℂ)=(g (i+r)).rootMultiplicity (t:ℂ) := by
    rw [Polynomial.eq_rootMultiplicity_map (f := σ.toRingHom) σ.toRingEquiv.injective (t:ℂ),
      pack,map_ratCast,Polynomial.rootMultiplicity_C_mul un]
  have reach : ∀ (r i j : Fin 5), r≠0 → ∃ n : Fin 5, i+(n:Fin 5)*r=j := by decide
  obtain ⟨n,hn⟩ := reach r i j rn
  have chain (n : ℕ) : (g i).rootMultiplicity (t:ℂ)=
      (g (i+(n:Fin 5)*r)).rootMultiplicity (t:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,←step,←ih]
  simpa only [Fin.cast_val_eq_self,hn] using chain n.val

end
end SquareFreeQuintic
