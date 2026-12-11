/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicProjectiveDegree
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentTimeBounds
public import SquareFreeQuintic.Geometry.Surfaces.Plane.Intersection.PlaneBezoutPoints
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentConicProjectiveDegree
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Tangent.QuadricTangentHomogeneousPencil
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricSegreSections
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricAffineFunctionField
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedChart
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricParameterLocalLength
import Mathlib.Tactic

/-! The parameter orders as intersection lengths on the actual Segre chart. -/

@[expose] public section
namespace SquareFreeQuintic

open MvPolynomial Finset
noncomputable section

local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "B" => MvPolynomial (Fin 5) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "U" => Polynomial ℂ
local notation "V" => Fin 5 → ℂ
local notation "W" => Fin 4 → ℂ

/-- The two affine parameter charts on each normalized coordinate conic. -/
def quadricTangentConicParameter {R : Type*} [CommRing R] (reciprocal : Bool) (i : Fin 5) (half t : R) :
    Fin 5 → R :=
  if reciprocal then quadricTangentConicVector i 1 ((t-1)*half) else quadricTangentConicAffine i half t

private theorem conicParameterOn {R : Type*} [CommRing R] (reciprocal : Bool) (i : Fin 5) (half t : R) :
    let v := quadricTangentConicParameter reciprocal i half t
    (∑ j,v j)=0 ∧ quadricTangentNormalizedForm v=0 ∧ v i=0 := by
  cases reciprocal
  · exact quadricTangentConicOn i t ((1-t)*half)
  · exact quadricTangentConicOn i 1 ((t-1)*half)

private theorem conicParameterValue (reciprocal : Bool) (i : Fin 5) (F : B) (t : ℂ) :
    (aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)) F).eval t =
      aeval (quadricTangentConicParameter reciprocal i (1/2:ℂ) t) F := by
  cases reciprocal
  · exact quadricTangentConicRestrictionValue i F t
  · exact reciprocalRestrictionValue i F t

private theorem conicParameterZero (reciprocal : Bool) (i : Fin 5) {F : B} {n : ℕ} (hom : F.IsHomogeneous n)
    (zero : aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)) F=0)
    (x : V) (sum : (∑ j,x j)=0) (form : quadricTangentNormalizedForm x=0) (on : x i=0) : aeval x F=0 := by
  apply quadricTangentConicRestrictionZero i hom _ x sum form on
  cases reciprocal
  · exact zero
  · change quadricTangentConicReciprocalRestriction i F=0 at zero
    rw [conicReciprocalReflect i hom,Polynomial.reflect_eq_zero_iff] at zero
    exact zero

private def conicParameterNum {R : Type*} [CommRing R] (x : Fin 5 → R) : R := -x 2-x 4

private def conicParameterDen {R : Type*} [CommRing R] (reciprocal : Bool) (x : Fin 5 → R) : R :=
  if reciprocal then x 4-x 2 else -4*x 0-x 2-3*x 4

private theorem conicParameterRecover {R : Type*} [CommRing R] (reciprocal : Bool) (i : Fin 5) (half t : R)
    (halfEq : 2*half=1) :
    let x (j : Fin 5) := quadricTangentConicParameter reciprocal i half t (j+(i-3))
    conicParameterDen reciprocal x=1 ∧ conicParameterNum x=t := by
  have cancel (j : Fin 5) : j+(i-3)+(3-i)=j := by abel
  cases reciprocal
  · simp only [conicParameterDen,conicParameterNum,quadricTangentConicParameter,quadricTangentConicAffine,
      Bool.false_eq_true,ite_false,quadricTangentConicVector,Function.comp_apply]
    change -4*quadricTangentConicBase t ((1-t)*half) (0+(i-3)+(3-i)) -
      quadricTangentConicBase t ((1-t)*half) (2+(i-3)+(3-i)) -
      3*quadricTangentConicBase t ((1-t)*half) (4+(i-3)+(3-i))=1 ∧
      -quadricTangentConicBase t ((1-t)*half) (2+(i-3)+(3-i))-
      quadricTangentConicBase t ((1-t)*half) (4+(i-3)+(3-i))=t
    simp only [cancel]
    let v := (1-t)*half
    change -4*(-v^2)-(-t*(t+v))-3*(-t*v)=1 ∧ -(-t*(t+v))-(-t*v)=t
    dsimp only [v]
    constructor
    · linear_combination ((1-t)*(t+2*half*(1-t)+1))*halfEq
    · linear_combination (t*(1-t))*halfEq
  · simp only [conicParameterDen,conicParameterNum,quadricTangentConicParameter,
      ite_true,quadricTangentConicVector,Function.comp_apply]
    change quadricTangentConicBase 1 ((t-1)*half) (4+(i-3)+(3-i))-
      quadricTangentConicBase 1 ((t-1)*half) (2+(i-3)+(3-i))=1 ∧
      -quadricTangentConicBase 1 ((t-1)*half) (2+(i-3)+(3-i))-
      quadricTangentConicBase 1 ((t-1)*half) (4+(i-3)+(3-i))=t
    simp only [cancel]
    let v := (t-1)*half
    change -1*v-(-1*(1+v))=1 ∧ -(-1*(1+v))-(-1*v)=t
    dsimp only [v]
    constructor
    · ring
    · linear_combination (t-1)*halfEq

/-- The homogeneous Segre coordinates of a point of either conic parameter chart. -/
def quadricTangentConicSegre (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (reciprocal : Bool) (i : Fin 5) (t : ℂ) : W :=
  E (quadricTangentLeftVector ρ c (quadricTangentConicParameter reciprocal i (1/2:ℂ) t))

private theorem conicSegreDet (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (reciprocal : Bool) (i : Fin 5) (t : ℂ) :
    let z := quadricTangentConicSegre ρ c E reciprocal i t
    z 0*z 3=z 1*z 2 := by
  let v := quadricTangentConicParameter reciprocal i (1/2:ℂ) t
  have on := conicParameterOn reciprocal i (1/2:ℂ) t
  apply sub_eq_zero.mp
  have eq := model (quadricTangentLeftVector ρ c v)
  rw [quadricTangentNormalizeLeftVector ρ c live v on.1,on.2.1,mul_zero] at eq
  exact eq

private theorem conicSegreNormalize (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ i,c i≠0)
    (E : W ≃ₗ[ℂ] W) (v : V) (sum : (∑ j,v j)=0) :
    quadricTangentNormalize ρ c (E.symm (E (quadricTangentLeftVector ρ c v)))=v := by
  rw [E.symm_apply_apply,quadricTangentNormalizeLeftVector ρ c live v sum]

private theorem normalizedScale (ρ : Equiv.Perm (Fin 5)) (c : V) (a : ℂ) (w : W) :
    quadricTangentNormalize ρ c (a • w)=a • quadricTangentNormalize ρ c w := by
  funext j
  let f := quadricLeftLinearCoordinate (quadricTangentCoordinateFrame ρ) c (ρ j)
  change c (ρ j)*f (a • w)=a*(c (ρ j)*f w)
  rw [f.map_smul,smul_eq_mul]
  ring

private theorem conicSegreAffine (z : W) (det : z 0*z 3=z 1*z 2) (live : z 3≠0) :
    z=z 3 • quadricAffineSegrePoint (![z 1/z 3,z 2/z 3] : Fin 2 → ℂ) := by
  funext j
  fin_cases j
  · change z 0=z 3*(z 1/z 3*(z 2/z 3))
    field_simp [live]
    linear_combination det
  · exact (mul_div_cancel₀ _ live).symm
  · exact (mul_div_cancel₀ _ live).symm
  · exact (mul_one _).symm

private def chartLeftSection (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (j : Fin 5) : P :=
  C (c (ρ j))*linearCoordinateEquation
    ((quadricLeftLinearCoordinate (quadricTangentCoordinateFrame ρ) c (ρ j)).comp E.symm.toLinearMap)

private theorem chartLeftSectionValue (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (j : Fin 5) (z : W) :
    aeval z (chartLeftSection ρ c E j)=quadricTangentNormalize ρ c (E.symm z) j := by
  rw [chartLeftSection,map_mul,aeval_C,Algebra.algebraMap_self_apply,linearCoordinateEquationEval]
  rfl

private theorem chartLeftSectionHom (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (j : Fin 5) :
    (chartLeftSection ρ c E j).IsHomogeneous 1 := by
  simp only [chartLeftSection,linearCoordinateEquation]
  exact (isHomogeneous_C (Fin 4) (c (ρ j))).mul (fibreCentreLinearEquationHom _)

private theorem chartLeftSectionAffine (ρ : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (j : Fin 5) :
    quadricSegreDehomogenize (chartLeftSection ρ c E j) =
      C (c (ρ j))*quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ j) := by
  rw [chartLeftSection,map_mul,show quadricSegreDehomogenize (C (c (ρ j)))=C (c (ρ j)) from
    quadricSegreDehomogenize.commutes _]
  exact congrArg (fun F : A => C (c (ρ j))*F)
    (coordinateViaLinearPolynomial 1 (quadricTangentCoordinateFrame ρ) c E (ρ j)).symm

private theorem splitChartCoordinateDegree (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W)
    (i : Fin 5) (j : Fin 2) : (quadricChartCoordinate 1 e c E i).degreeOf j≤1 := by
  let w (l : Fin 4) := cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i
  have eq : quadricChartCoordinate 1 e c E i =
      C (w 0)*(X 0*X 1)+C (w 1)*X 0+C (w 2)*X 1+C (w 3) :=
    coordinateExpression 1 e c E i
  rw [eq]
  exact segreAxisDegree w j

private theorem conicChartCoordinateLive (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (i : Fin 5) : quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)≠0 := by
  intro zero
  let q := quadricTangentConicSegre ρ c E false (i+3) 0
  let v := quadricTangentConicParameter false (i+3) (1/2:ℂ) 0
  have hom := chartLeftSectionHom ρ c E i
  have dehom : quadricSegreDehomogenize (chartLeftSection ρ c E i)=0 := by
    rw [chartLeftSectionAffine,zero,mul_zero]
  have eval := quadricSegreHomogeneousZero hom dehom q (conicSegreDet ρ c live E d model false (i+3) 0)
  rw [chartLeftSectionValue,show quadricTangentNormalize ρ c (E.symm q)=v from
    conicSegreNormalize ρ c live E v (conicParameterOn false (i+3) (1/2:ℂ) 0).1] at eval
  change quadricTangentConicBase (0:ℂ) ((1-0)*(1/2)) (i+(3-(i+3)))=0 at eval
  rw [show i+(3-(i+3))=0 by abel] at eval
  norm_num [quadricTangentConicBase] at eval

private theorem conicTraceVanishing (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (reciprocal : Bool) (i : Fin 5) (G : A) (H : P) {n : ℕ} (hom : H.IsHomogeneous n)
    (eqH : quadricSegreDehomogenize H=G)
    (traceZero : aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U))
      (segreSectionPull (E.toLinearMap.comp (quadricTangentLeftVector ρ c)) H)=0) :
    G ∈ Ideal.span {quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)} := by
  let e := quadricTangentCoordinateFrame ρ
  let a := quadricChartCoordinate 1 e c E (ρ i)
  let T := E.toLinearMap.comp (quadricTangentLeftVector ρ c)
  have van (q : Fin 2 → ℂ) (on : eval q a=0) : eval q G=0 := by
    let y := quadricAffineSegrePoint q
    let w := E.symm y
    let x := quadricTangentNormalize ρ c w
    have sum : (∑ j,x j)=0 := quadricTangentNormalizeSum ρ c live w
    have norm : T x=y := by
      change E (quadricTangentLeftVector ρ c x)=y
      rw [quadricTangentLeftVectorNormalize ρ c live w,E.apply_symm_apply]
    have form := model w
    rw [E.apply_symm_apply] at form
    change y 0*y 3-y 1*y 2=d*quadricTangentNormalizedForm x at form
    have det : y 0*y 3-y 1*y 2=0 := by simp [y,quadricAffineSegrePoint]
    have good := (mul_eq_zero.mp (form.symm.trans det)).resolve_left dn
    have hit : x i=0 := by
      have expression := quadricChartCoordinateValue 1 e c E (ρ i) q
      change aeval q a=cubicCommonSpaceLift e c w (ρ i) at expression
      change c (ρ i)*cubicCommonSpaceLift e c w (ρ i)=0
      rw [←expression,aeval_eq_eval,on,mul_zero]
    have ev := conicParameterZero reciprocal i (segreSectionPullHom T hom) traceZero x sum good hit
    rw [segreSectionPullEval,norm,←segreDehomogenizeValue,eqH,aeval_eq_eval] at ev
    exact ev
  have rad : G∈(Ideal.span {a} : Ideal A).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro q hq
    exact van q (hq _ (Ideal.mem_span_singleton_self _))
  obtain ⟨j,hj⟩ := Ideal.mem_radical_iff.mp rad
  have sq : Squarefree a := squarefreeOfSmallAxisDegrees a
    (conicChartCoordinateLive ρ c live E d model i) (splitChartCoordinateDegree e c E (ρ i))
  exact Ideal.mem_span_singleton.mpr (sq.isRadical j G (Ideal.mem_span_singleton.mp hj))

set_option maxHeartbeats 2600000 in
/-- In either parameter chart, the denominator section cuts the actual
coordinate conic with the multiplicity of its polynomial root. The
nonzero last Segre coordinate is the open condition for the ambient chart. -/
theorem quadricTangentConicLocalLength (ρ : Equiv.Perm (Fin 5)) (c : V) (live : ∀ j,c j≠0)
    (E : W ≃ₗ[ℂ] W) (d : ℂ) (dn : d≠0)
    (model : ∀ w, E w 0*E w 3-E w 1*E w 2=d*quadricTangentNormalizedForm (quadricTangentNormalize ρ c w))
    (reciprocal : Bool) (i : Fin 5) (t : ℂ) (L : A) (F : B) {k : ℕ} (hom : F.IsHomogeneous k)
    (cap : ∀ j, L.degreeOf j≤k)
    (same : ∀ p : Fin 2 → ℂ,
      aeval (quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint p))) F=aeval p L)
    (nonzero : aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)) F≠0) :
    let z := quadricTangentConicSegre ρ c E reciprocal i t
    z 3≠0 → planeAffinePointLength ![z 1/z 3,z 2/z 3]
      (quadricChartCoordinate 1 (quadricTangentCoordinateFrame ρ) c E (ρ i)) L =
      ((aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)) F).rootMultiplicity t:ℕ∞) := by
  classical
  intro z zl
  let p : Fin 2 → ℂ := ![z 1/z 3,z 2/z 3]
  let m := (vanishingIdeal ℂ {p} : Ideal A)
  let e := quadricTangentCoordinateFrame ρ
  let a (j : Fin 5) : A := quadricChartCoordinate 1 e c E (ρ j)
  let α (j : Fin 5) : A := C (c (ρ j))*a j
  let v := quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)
  let T := E.toLinearMap.comp (quadricTangentLeftVector ρ c)
  let trace : P →ₐ[ℂ] U := (aeval v).comp (segreSectionPull T)
  let Z (j : Fin 4) : U := trace (X j)
  have traceEq : aeval Z=trace := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
  have traceVal (G : P) (s : ℂ) : (trace G).eval s=aeval (quadricTangentConicSegre ρ c E reciprocal i s) G := by
    change ((aeval v) (segreSectionPull T G)).eval s=_
    rw [conicParameterValue,segreSectionPullEval]
    rfl
  have zval (s : ℂ) (j : Fin 4) : (Z j).eval s=quadricTangentConicSegre ρ c E reciprocal i s j := by
    simp only [Z,traceVal,aeval_X]
  have determinant : Z 0*Z 3=Z 1*Z 2 := by
    apply Polynomial.funext
    intro s
    simp only [Polynomial.eval_mul,zval]
    exact conicSegreDet ρ c live E d model reciprocal i s
  let S := Localization.AtPrime (quadricParameterIdeal t)
  let ι : U →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ U S
  let h := ι (Z 3)
  have hu : IsUnit h := (IsLocalization.AtPrime.isUnit_to_map_iff S (quadricParameterIdeal t) (Z 3)).mpr (by
    change (Z 3).eval t≠0
    rwa [zval])
  let u := hu.unit
  let inv : S := ↑u⁻¹
  have hn : h*inv=1 := by
    change h*(↑u⁻¹:S)=1
    rw [←hu.unit_spec,Units.mul_inv]
  let x : Fin 2 → S := ![ι (Z 1)*inv,ι (Z 2)*inv]
  let f : A →ₐ[ℂ] S := aeval x
  have onScale : (fun j => ι (Z j))=h • quadricAffineSegrePoint x := by
    funext j
    fin_cases j
    · change ι (Z 0)=h*((ι (Z 1)*inv)*(ι (Z 2)*inv))
      have eq := congrArg ι determinant
      rw [map_mul,map_mul] at eq
      change ι (Z 0)*h=ι (Z 1)*ι (Z 2) at eq
      calc
        _ = (ι (Z 1)*ι (Z 2))*inv := by rw [←eq,mul_assoc,hn,mul_one]
        _ = _ := by linear_combination -(ι (Z 1)*ι (Z 2)*inv)*hn
    · change ι (Z 1)=h*(ι (Z 1)*inv)
      linear_combination -(ι (Z 1))*hn
    · change ι (Z 2)=h*(ι (Z 2)*inv)
      linear_combination -(ι (Z 2))*hn
    · exact (mul_one _).symm
  have evalScale (G : P) {n : ℕ} (d : G.IsHomogeneous n) :
      ι (trace G)=h^n*f (quadricSegreDehomogenize G) := by
    rw [←traceEq,comp_aeval_apply,onScale,d.aeval_smul_of_algebra,smul_eq_mul]
    congr 1
    change aeval (quadricAffineSegrePoint x) G=aeval x (aeval (quadricAffineSegrePoint (X : Fin 2 → A)) G)
    rw [comp_aeval_apply,show (fun j => aeval x (quadricAffineSegrePoint (X : Fin 2 → A) j)) =
      quadricAffineSegrePoint x from funext fun j => evaluateChartPoint 1 x j]
  have leftTrace (j : Fin 5) : trace (chartLeftSection ρ c E j)=v j := by
    apply Polynomial.funext
    intro s
    rw [traceVal,chartLeftSectionValue]
    have on := conicParameterOn reciprocal i (1/2:ℂ) s
    rw [show quadricTangentNormalize ρ c (E.symm (quadricTangentConicSegre ρ c E reciprocal i s)) =
      quadricTangentConicParameter reciprocal i (1/2:ℂ) s from conicSegreNormalize ρ c live E _ on.1]
    have eq := conicParameterValue reciprocal i (X j) s
    simpa only [v,aeval_X] using eq.symm
  have leftValue (j : Fin 5) : ι (v j)=h*f (α j) := by
    have eq := evalScale (chartLeftSection ρ c E j) (chartLeftSectionHom ρ c E j)
    rwa [leftTrace,pow_one,chartLeftSectionAffine] at eq
  have kill : f (a i)=0 := by
    have eq := leftValue i
    have zero : v i=0 := (conicParameterOn reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U)).2.2
    rw [zero,map_zero,show α i=C (c (ρ i))*a i from rfl,map_mul] at eq
    have liveC : IsUnit (f (C (c (ρ i)))) := ((IsUnit.mk0 _ (live _)).map C).map f
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left hu.ne_zero)).resolve_left liveC.ne_zero
  have resInv : parameterResidue t inv=(z 3)⁻¹ := by
    have eq := congrArg (parameterResidue t) hn
    change parameterResidue t (ι (Z 3)*inv)=parameterResidue t 1 at eq
    rw [map_mul,map_one,show parameterResidue t (ι (Z 3))=(Z 3).eval t from parameterResidueValue t _,zval] at eq
    change z 3*parameterResidue t inv=1 at eq
    exact eq_inv_of_mul_eq_one_right eq
  have pointMap : (parameterResidue t).comp f.toRingHom=(aeval p).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change parameterResidue t (f (C b))=aeval p (C b)
      rw [show (aeval p) (C b)=b by simp,show f (C b)=ι (Polynomial.C b) from f.commutes b,
        show parameterResidue t (ι (Polynomial.C b))=(Polynomial.C b).eval t from parameterResidueValue t _,Polynomial.eval_C]
    · intro j
      change parameterResidue t (aeval x (X j))=aeval p (X j)
      rw [aeval_X,aeval_X]
      fin_cases j
      · change parameterResidue t (ι (Z 1)*inv)=z 1/z 3
        rw [map_mul,show parameterResidue t (ι (Z 1))=(Z 1).eval t from parameterResidueValue t _,zval,resInv,div_eq_mul_inv]
      · change parameterResidue t (ι (Z 2)*inv)=z 2/z 3
        rw [map_mul,show parameterResidue t (ι (Z 2))=(Z 2).eval t from parameterResidueValue t _,zval,resInv,div_eq_mul_inv]
  have atPoint (G : A) : IsUnit (f G) ↔ G∉m := by
    rw [parameterUnit,show parameterResidue t (f G)=aeval p G from DFunLike.congr_fun pointMap G,
      show m=vanishingIdeal ℂ {p} from rfl,mem_vanishingIdeal_singleton_iff,aeval_eq_eval]
  let Y (j : Fin 5) := α (j+(i-3))
  let V₀ (j : Fin 5) := v (j+(i-3))
  let num : A := conicParameterNum Y
  let den : A := conicParameterDen reciprocal Y
  have halfEq : (2:U)*Polynomial.C (1/2:ℂ)=1 := by
    rw [← Polynomial.C_ofNat,← map_mul]
    norm_num
  have recover := conicParameterRecover reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U) halfEq
  have left (j : Fin 5) : ι (V₀ j)=h*f (Y j) := leftValue (j+(i-3))
  have hDen : h*f den=1 := by
    have eq := congrArg ι recover.1
    change ι (conicParameterDen reciprocal V₀)=ι 1 at eq
    cases reciprocal <;>
      simp only [den,conicParameterDen,ite_false,ite_true,Bool.false_eq_true,map_sub,map_mul,map_neg,map_ofNat,
        map_one,left] at eq ⊢ <;> linear_combination eq
  have hNum : h*f num=ι (Polynomial.X:U) := by
    have eq := congrArg ι recover.2
    change ι (conicParameterNum V₀)=ι (Polynomial.X:U) at eq
    simp only [num,conicParameterNum,map_sub,map_neg,left] at eq ⊢
    linear_combination eq
  have denLive : den∉m := (atPoint den).mp (IsUnit.of_mul_eq_one h (by simpa only [mul_comm] using hDen))
  have recoverParam : f num=f den*ι (Polynomial.X:U) := by
    apply (mul_right_inj' hu.ne_zero).mp
    rw [hNum,←mul_assoc,hDen,one_mul]
  have ker : RingHom.ker f.toRingHom=Ideal.span {a i} := by
    apply le_antisymm
    · intro G mem
      let n := max (G.degreeOf 0) (G.degreeOf 1)
      have degree (j : Fin 2) : G.degreeOf j≤n := by
        fin_cases j
        · exact le_max_left _ _
        · exact le_max_right _ _
      obtain ⟨H,dH,eqH⟩ := quadricSegreHomogeneousLift G n degree
      have scaled := evalScale H dH
      rw [eqH,show f G=0 from mem,mul_zero] at scaled
      have traceZero : trace H=0 := by
        exact IsLocalization.injective S (quadricParameterIdeal t).primeCompl_le_nonZeroDivisors
          (scaled.trans (map_zero ι).symm)
      exact conicTraceVanishing ρ c live E d dn model reciprocal i G H dH eqH traceZero
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr kill)
  obtain ⟨H,dH,eqH⟩ := quadricSegreHomogeneousLift L k cap
  have matchTrace : trace H=aeval v F := by
    apply Polynomial.eq_of_infinite_eval_eq
    have Zn : Z 3≠0 := by intro hn; exact zl (by simpa only [hn,Polynomial.eval_zero] using (zval t 3).symm)
    apply (Polynomial.finite_setOfPred_isRoot Zn).infinite_compl.mono
    intro s good
    let y := quadricTangentConicSegre ρ c E reciprocal i s
    let q : Fin 2 → ℂ := ![y 1/y 3,y 2/y 3]
    have yn : y 3≠0 := by change ¬ Polynomial.IsRoot (Z 3) s at good; rwa [Polynomial.IsRoot.def,zval] at good
    have det := conicSegreDet ρ c live E d model reciprocal i s
    have scaled := conicSegreAffine y det yn
    have atParam : quadricTangentConicParameter reciprocal i (1/2:ℂ) s =
        y 3 • quadricTangentNormalize ρ c (E.symm (quadricAffineSegrePoint q)) := by
      have on := conicParameterOn reciprocal i (1/2:ℂ) s
      have eq := conicSegreNormalize ρ c live E _ on.1
      change quadricTangentNormalize ρ c (E.symm y)=_ at eq
      conv_lhs at eq => rw [scaled]
      rw [map_smul,normalizedScale] at eq
      exact eq.symm
    change (trace H).eval s=(aeval v F).eval s
    rw [traceVal,conicParameterValue,atParam,hom.aeval_smul_of_algebra,smul_eq_mul,same]
    exact (quadricSegreHomogeneousEval dH y det yn).trans (by rw [eqH])
  have scaled := evalScale H dH
  rw [matchTrace,eqH] at scaled
  have assoc : Associated (f L) (ι (aeval v F)) :=
    ⟨(hu.pow k).unit,by rw [(hu.pow k).unit_spec,mul_comm,←scaled]⟩
  exact quadricParameterLocalIntersection t m f atPoint (a i) L num den ker denLive recoverParam _ nonzero assoc

/-- The original small pencil admits one lift whose denominator computes
the actual local lengths in both parameter charts of all five conics. -/
theorem quadricTangentSmallPencilConicLengths {K : Type} [Field K] [Algebra ℂ K] {D : Branch K} {c : V} {h : ℕ}
    (m : QuadricTangentSmallPencil D c h) (live : ∀ i,c i≠0) :
    ∃ P₁ : QuadricTangentHomogeneousPencil (D.θ ∘ m.numbering) 6,
      (∀ p : Fin 2 → ℂ,
        let x := quadricTangentNormalize m.numbering c (m.chart.symm (quadricAffineSegrePoint p))
        aeval x P₁.numerator=aeval p m.numerator ∧ aeval x P₁.denominator=aeval p m.denominator) ∧
      ∀ (reciprocal : Bool) (i : Fin 5) (t : ℂ),
        let z := quadricTangentConicSegre m.numbering c m.chart reciprocal i t
        z 3≠0 → planeAffinePointLength ![z 1/z 3,z 2/z 3]
          (quadricChartCoordinate 1 (quadricTangentCoordinateFrame m.numbering) c m.chart (m.numbering i)) m.denominator =
          ((aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U))
            P₁.denominator).rootMultiplicity t:ℕ∞) := by
  obtain ⟨P₁,agreement⟩ := quadricTangentSmallPencilLift m live
  obtain ⟨η,r,δ,ηn,rn,sq,coordinates⟩ := m.normalizedChart
  have d : η^2/2≠0 := div_ne_zero (pow_ne_zero _ ηn) (by norm_num)
  have cap (j : Fin 2) : m.denominator.degreeOf j≤6 :=
    (le_max_right _ _).trans (((m.axisDegree j).trans m.degreeSix).le)
  refine ⟨P₁,agreement,fun reciprocal i t => ?_⟩
  have nonzero : aeval (quadricTangentConicParameter reciprocal i (Polynomial.C (1/2:ℂ)) (Polynomial.X:U))
      P₁.denominator≠0 := by
    cases reciprocal
    · exact P₁.restrictionLive i
    · change quadricTangentConicReciprocalRestriction i P₁.denominator≠0
      rw [conicReciprocalReflect i P₁.denominatorHom]
      exact Polynomial.reflect_eq_zero_iff.not.mpr (P₁.restrictionLive i)
  exact quadricTangentConicLocalLength m.numbering c live m.chart (η^2/2) d
    (quadricTangentNormalizedDeterminant m.numbering c live m.chart η r δ rn sq coordinates)
    reciprocal i t m.denominator P₁.denominator P₁.denominatorHom cap (fun p => (agreement p).2) nonzero

end
end SquareFreeQuintic
