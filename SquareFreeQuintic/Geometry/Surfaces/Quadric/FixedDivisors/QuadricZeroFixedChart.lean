/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineRelPrimeCoordinates
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.FixedDivisors.QuadricZeroFixedAffine
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Intersection.QuadricAffineRelPrimeCoordinates
import all SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricPencilRulingDegree
import SquareFreeQuintic.Geometry.Surfaces.Quadric.Projections.QuadricLeftVertex
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

/-! The primitive time pencil on the actual quadric when the fixed contribution is zero. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "V" => Fin 5 → ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ

private theorem coordinateExpression (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V)
    (E : W ≃ₗ[ℂ] W) (i : Fin 5) :
    let w (l : Fin 4) := cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i
    quadricChartCoordinate j e c E i =
      C (w 0)*(X 0*X j)+C (w 1)*X 0+C (w 2)*X 1+C (w 3) := by
  simp [quadricChartCoordinate, quadricChartPoint, Fin.sum_univ_four]

private theorem squarefreeOfSmallAxisDegrees (G : A) (live : G ≠ 0)
    (degree : ∀ i, G.degreeOf i ≤ 1) : Squarefree G := by
  intro H h
  obtain ⟨R,eq⟩ := h
  have hn : H ≠ 0 := fun zero => live (by rw [eq,zero,zero_mul,zero_mul])
  have rn : R ≠ 0 := fun zero => live (by rw [eq,zero,mul_zero])
  apply unitOfZeroAxisDegrees H hn
  intro i
  have bound := degree i
  rw [eq,degreeOf_mul_eq (mul_ne_zero hn hn) rn,degreeOf_mul_eq hn hn] at bound
  omega

private theorem segreAxisDegree (w : W) (l : Fin 2) :
    (C (w 0)*(X 0*X 1)+C (w 1)*X 0+C (w 2)*X 1+C (w 3):A).degreeOf l ≤ 1 := by
  have add {F G : A} (a : F.degreeOf l ≤ 1) (b : G.degreeOf l ≤ 1) :
      (F+G).degreeOf l ≤ 1 := (degreeOf_add_le l F G).trans (max_le a b)
  have prod : ((X 0*X 1):A).degreeOf l ≤ 1 := (degreeOf_mul_le l _ _).trans (by
    fin_cases l <;> norm_num [degreeOf_X])
  refine add (add (add ((degreeOf_C_mul_le _ _ _).trans prod) ?_) ?_) (by simp)
  · exact (degreeOf_C_mul_le _ _ _).trans (by fin_cases l <;> norm_num [degreeOf_X])
  · exact (degreeOf_C_mul_le _ _ _).trans (by fin_cases l <;> norm_num [degreeOf_X])

private theorem coneCoordinatePrime (w : W) (live : w 2 ≠ 0) :
    Prime (C (w 0)*(X 0*X 0)+C (w 1)*X 0+C (w 2)*X 1+C (w 3):A) := by
  let R := MvPolynomial {j : Fin 2 // j ≠ 1} ℂ
  let φ := polynomialInAxis 1
  let v : R := X ⟨0,by decide⟩
  let u : R := C (w 2)
  let G : A := C (w 0)*(X 0*X 0)+C (w 1)*X 0+C (w 2)*X 1+C (w 3)
  let H : R := C (w 0)*(v*v)+C (w 1)*v+C (w 3)
  have valueC (r : ℂ) : φ (C r) = Polynomial.C (C r) := φ.commutes r
  have form : φ G = Polynomial.C u*Polynomial.X+Polynomial.C H := by
    rw [show G = C (w 2)*X 1+(C (w 0)*(X 0*X 0)+C (w 1)*X 0+C (w 3)) by
      dsimp only [G]
      ring]
    simp only [map_add,map_mul,valueC,show φ (X 1) = Polynomial.X from polynomialInAxis_self 1,
      show φ (X 0) = Polynomial.C v from polynomialInAxis_other 1 0 (by decide)]
    simp only [← Polynomial.C_mul,← Polynomial.C_add,u,H]
  have unit : IsUnit u := (IsUnit.mk0 _ live).map C
  apply (MulEquiv.prime_iff φ).mp
  rw [form]
  exact (Polynomial.irreducible_C_mul_X_add_C unit.ne_zero unit.isRelPrime_left).prime

set_option maxHeartbeats 1200000 in
private theorem coneChartVertexCoefficient {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (e : Equiv.Perm (Fin 5)) (c : V) (live : c (e 3) ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ x, Q x = aeval x F)
    (E : W ≃ₗ[ℂ] W) (model : ∀ x, quadricChartForm 0 (E x) = Q x) :
    ∀ i, cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) 2)) i ≠ 0 := by
  let U := cubicCommonPlaneCoordinates e
  let b : W := Pi.basisFun ℂ (Fin 4) 2
  let v := cubicCommonSpaceLift e c (E.symm b)
  have proj : v ∘ U = E.symm b := cubicCommonSpaceLiftProjection e c _
  have nz : v ≠ 0 := by
    intro h
    have dead : E.symm b = 0 := by rw [←proj,h]; rfl
    have bad := congrArg E dead
    rw [E.apply_symm_apply,map_zero] at bad
    exact (Pi.basisFun ℂ (Fin 4)).ne_zero 2 bad
  apply quadricLeftVertexCoordinates D full degree nz
  apply (quadricLeftVertexRadical D e c live relation F hom irr kernel Q form v).mpr
  refine ⟨by simpa [v] using cubicCommonSpaceLiftRelation e c live (E.symm b),fun x => ?_⟩
  rw [proj,QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
  simp only [← model,map_add,E.apply_symm_apply]
  simp [quadricChartForm_apply,Pi.add_apply,b,Pi.basisFun_apply]

set_option maxHeartbeats 1200000 in
/-- Every coordinate section is reduced in the polynomial chart of the
actual quadric. On the cone the vertex coordinate gives a nonzero linear coefficient. -/
theorem quadricChartCoordinateSquarefree {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2)
    (e : Equiv.Perm (Fin 5)) (c : V) (live : c (e 3) ≠ 0) (relation : ∑ i,c i • D.a i = 0)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F ∣ G)
    (Q : QuadraticForm ℂ W) (form : ∀ x, Q x = aeval x F) (j : Fin 2)
    (E : W ≃ₗ[ℂ] W) (model : ∀ x, quadricChartForm j (E x) = Q x)
    (i : Fin 5) (nonzero : quadricChartCoordinate j e c E i ≠ 0) :
    Squarefree (quadricChartCoordinate j e c E i) := by
  let w (l : Fin 4) := cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i
  have eq : quadricChartCoordinate j e c E i =
      C (w 0)*(X 0*X j)+C (w 1)*X 0+C (w 2)*X 1+C (w 3) :=
    coordinateExpression j e c E i
  fin_cases j
  · exact eq.symm ▸ (coneCoordinatePrime w
      (coneChartVertexCoefficient D full degree e c live relation F hom irr kernel Q form E model i)).squarefree
  · apply squarefreeOfSmallAxisDegrees _ nonzero
    rw [eq]
    exact segreAxisDegree w

set_option maxHeartbeats 1200000 in
/-- A prescribed normal-form chart realizes the zero-fixed-part pencil and
the five root squares in its polynomial ring. -/
theorem quadricZeroFixedPencilOnChart {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ) (zero : ∀ i, branchTimeCoordinateLeft D z i = 0)
    (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (cnz : ∀ i, c i ≠ 0) (relation : ∑ i,c i • D.a i=0)
    (F : P) (hom : F.IsHomogeneous 2) (irr : Irreducible F)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F∣G)
    (Q : QuadraticForm ℂ W) (form : ∀ x, Q x=aeval x F)
    (E : W ≃ₗ[ℂ] W) (model : ∀ x, quadricChartForm j (E x)=Q x) :
    ∃ (p : Fin 2 → K) (s : K) (N L : A),
      let a := quadricChartCoordinate j e c E
      AlgebraicIndependent ℂ p ∧ IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧
      s ≠ 0 ∧ L ≠ 0 ∧ IsRelPrime N L ∧ aeval p N = D.n*aeval p L ∧
      (∀ i, aeval p (a i) = s*D.a i) ∧ (∀ i, Squarefree (a i)) ∧
      (∀ i k, i ≠ k → IsRelPrime (a i) (a k)) ∧ (∀ i, (a i)^2 ∣ N-C (D.θ i)*L) := by
  have eqModel (x : W) : quadricChartForm j (E x) = aeval x F := (model x).trans (form x)
  obtain ⟨p,s,N,L,ind,gen,snz,Lnz,prim,ratio,value⟩ :=
    quadricAffineChartPencil D bir e c (cnz _) relation F hom kernel j E eqModel
  let a := quadricChartCoordinate j e c E
  have one : (1 : A) ∈ Submodule.span ℂ (Set.range a) := quadricChartCoordinateSpan j e c E 3
  have axes (i : Fin 2) : (X i : A) ∈ Submodule.span ℂ (Set.range a) := by
    fin_cases i
    · exact quadricChartCoordinateSpan j e c E 1
    · exact quadricChartCoordinateSpan j e c E 2
  have nonzero (i : Fin 5) : a i ≠ 0 := by
    intro dead
    exact mul_ne_zero snz (D.unitCoords i).1
      ((value i).symm.trans ((congrArg (aeval p) dead).trans (map_zero _)))
  have reduced (i : Fin 5) : Squarefree (a i) :=
    quadricChartCoordinateSquarefree D full degree e c (cnz _) relation F hom irr kernel Q form j E model i (nonzero i)
  have off (i k : Fin 5) (apart : i ≠ k) : IsRelPrime (a i) (a k) :=
    quadricAffineCoordinatesRelPrime D full degree p ind s snz a value one axes i k apart
  exact ⟨p,s,N,L,ind,gen,snz,Lnz,prim,
    ratio,value,reduced,off,fun i => quadricZeroFixedAffineRootSquare D full mixed z i (zero i)
      p ind gen s snz a value one axes (reduced i) (fun k apart => off i k apart.symm) N L prim ratio⟩

set_option maxHeartbeats 1200000 in
/-- The polynomial left chart realizes the actual birational time pencil
and the five simultaneous root squares when the fixed degree is zero. -/
theorem quadricZeroFixedChartPencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (z : ℂ)
    (zero : ∀ i, branchTimeCoordinateLeft D z i = 0) :
    ∃ (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : V) (E : W ≃ₗ[ℂ] W) (F : P)
      (p : Fin 2 → K) (s : K) (N L : A),
      let a := quadricChartCoordinate j e c E
      (∀ i, c i ≠ 0) ∧ (∑ i,c i • D.a i = 0) ∧ F.IsHomogeneous 2 ∧ Irreducible F ∧
      (∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G=0 ↔ F ∣ G) ∧
      (∀ x, quadricChartForm j (E x) = aeval x F) ∧
      AlgebraicIndependent ℂ p ∧ IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧
      s ≠ 0 ∧ L ≠ 0 ∧ IsRelPrime N L ∧ aeval p N = D.n*aeval p L ∧
      (∀ i, aeval p (a i) = s*D.a i) ∧ (∀ i, Squarefree (a i)) ∧
      (∀ i k, i ≠ k → IsRelPrime (a i) (a k)) ∧ (∀ i, (a i)^2 ∣ N-C (D.θ i)*L) := by
  let e := Equiv.refl (Fin 5)
  obtain ⟨_,c,cnz,relation⟩ := quadricLeftSpan D full degree
  obtain ⟨F,hom,irr,kernel⟩ := quadricLeftEquation D full degree (cubicCommonPlaneCoordinates e)
  obtain ⟨Q,form⟩ := homogeneousQuadricForm F hom
  obtain ⟨j,E,model⟩ := quadricIntegralChartForm F irr Q form
  obtain ⟨p,s,N,L,ind,gen,snz,Lnz,prim,ratio,value,reduced,off,square⟩ :=
    quadricZeroFixedPencilOnChart D full degree bir mixed z zero j e c cnz relation F hom irr kernel Q form E model
  exact ⟨j,e,c,E,F,p,s,N,L,cnz,relation,hom,irr,kernel,fun x => (model x).trans (form x),
    ind,gen,snz,Lnz,prim,ratio,value,reduced,off,square⟩

set_option maxHeartbeats 800000 in
/-- Dividing out the five root squares gives polynomial representatives of
the original right directions, with one common nonzero scaling. -/
theorem quadricAffineReducedCofactors {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (time : Transcendental ℂ D.n) (p : Fin 2 → K) (ind : AlgebraicIndependent ℂ p)
    (s : K) (snz : s ≠ 0) (a : Fin 5 → A) (value : ∀ i, aeval p (a i) = s*D.a i)
    (N L : A) (Lnz : L ≠ 0) (ratio : aeval p N = D.n*aeval p L)
    (square : ∀ i, (a i)^2 ∣ N-C (D.θ i)*L) :
    ∃ (t : K) (b : Fin 5 → A), t ≠ 0 ∧
      (∀ i, N-C (D.θ i)*L = (a i)^2*b i) ∧ (∀ i, aeval p (b i) = t*D.b i) := by
  choose b root using square
  let δ := D.n-algebraMap ℂ K (D.θ 0)
  let l := aeval p L
  let t := δ*l/s^2
  have dn : δ ≠ 0 := by
    change D.n-algebraMap ℂ K (D.θ 0) ≠ 0
    exact sub_ne_zero.mpr (fun eq => time (eq.symm ▸ isAlgebraic_algebraMap (D.θ 0)))
  have el : l ≠ 0 := (map_ne_zero_iff _ ind).mpr Lnz
  refine ⟨t,b,div_ne_zero (mul_ne_zero dn el) (pow_ne_zero _ snz),root,fun i => ?_⟩
  have h := congrArg (aeval p) (root i)
  simp only [map_sub,map_mul,map_pow,aeval_C] at h
  rw [ratio,← sub_mul,← D.incidence i,value,mul_pow] at h
  have cap : s^2*(D.a i)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ snz) (pow_ne_zero _ (D.unitCoords i).1)
  apply mul_left_cancel₀ cap
  rw [← h]
  dsimp only [t,δ,l]
  field_simp [snz]

end
end SquareFreeQuintic
