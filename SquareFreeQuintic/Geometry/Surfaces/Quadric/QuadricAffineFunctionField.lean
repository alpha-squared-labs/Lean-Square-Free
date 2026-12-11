/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Surfaces.Quadric.Rulings.QuadricRulingAffine
public import SquareFreeQuintic.Geometry.Surfaces.Quadric.QuadricChartForm
import SquareFreeQuintic.Geometry.Fibres.Centres.Sections.FibreCentreGenericHyperplanes
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! The affine parameters and the primitive pencil of the actual quadric function field. -/

@[expose] public section
namespace SquareFreeQuintic

open Finset Module MvPolynomial
noncomputable section

local notation "W" => Fin 4 → ℂ
local notation "P" => MvPolynomial (Fin 4) ℂ
local notation "A" => MvPolynomial (Fin 2) ℂ

def quadricAffineSegrePoint {R : Type*} [MulOneClass R] (x : Fin 2 → R) : Fin 4 → R :=
  ![x 0*x 1,x 0,x 1,1]

local notation "affineSegrePoint" => quadricAffineSegrePoint

/-- The affine point in the chart with last homogeneous coordinate one. -/
def quadricChartPoint {R : Type*} [MulOneClass R] (j : Fin 2) (x : Fin 2 → R) : Fin 4 → R :=
  ![x 0*x j,x 0,x 1,1]

private theorem chartPointOne {R : Type*} [MulOneClass R] (x : Fin 2 → R) :
    quadricChartPoint 1 x = affineSegrePoint x := rfl

private def linearCoordinateEquation (f : W →ₗ[ℂ] ℂ) : P :=
  fibreCentreLinearEquation (fun i => f (Pi.basisFun ℂ (Fin 4) i))

private theorem linearCoordinateEquationEval (f : W →ₗ[ℂ] ℂ) (w : W) :
    aeval w (linearCoordinateEquation f) = f w := by
  have exp := (Pi.basisFun ℂ (Fin 4)).sum_repr w
  have h := congrArg f exp
  simpa only [linearCoordinateEquation,fibreCentreLinearEquation,map_sum,map_mul,aeval_C,aeval_X,
    Algebra.algebraMap_self,RingHom.id_apply,Pi.basisFun_repr,map_smul,smul_eq_mul,mul_comm] using h

private theorem aeval_comp_coordinates {R : Type*} [CommRing R] [Algebra ℂ R] {ι κ : Type*}
    (z : ι → R) (T : κ → MvPolynomial ι ℂ) (G : MvPolynomial κ ℂ) :
    aeval z (aeval T G) = aeval (fun i => aeval z (T i)) G :=
  comp_aeval_apply ..

private theorem evaluateChartPoint {R : Type*} [CommRing R] [Algebra ℂ R]
    (j : Fin 2) (x : Fin 2 → R) (i : Fin 4) :
    aeval x (quadricChartPoint j (X : Fin 2 → A) i) = quadricChartPoint j x i := by
  fin_cases i <;> simp [quadricChartPoint]

/-- The original coordinate as a polynomial in the two affine parameters. -/
def quadricChartCoordinate (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (E : W ≃ₗ[ℂ] W) (i : Fin 5) : A :=
  ∑ l : Fin 4, C (cubicCommonSpaceLift e c (E.symm (Pi.basisFun ℂ (Fin 4) l)) i)*
    quadricChartPoint j (X : Fin 2 → A) l

private theorem coordinateViaLinearPolynomial (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (E : W ≃ₗ[ℂ] W) (i : Fin 5) :
    quadricChartCoordinate j e c E i = aeval (quadricChartPoint j (X : Fin 2 → A))
    (linearCoordinateEquation ((quadricLeftLinearCoordinate e c i).comp E.symm.toLinearMap))
    := by
  simp only [quadricChartCoordinate,linearCoordinateEquation,fibreCentreLinearEquation,
    map_sum,map_mul,aeval_C,aeval_X,MvPolynomial.algebraMap_eq]
  rfl

theorem quadricChartCoordinateValue (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (E : W ≃ₗ[ℂ] W) (i : Fin 5) (x : Fin 2 → ℂ) :
    aeval x (quadricChartCoordinate j e c E i) = cubicCommonSpaceLift e c (E.symm (quadricChartPoint j x)) i := by
  change aeval x (quadricChartCoordinate j e c E i) =
    ((quadricLeftLinearCoordinate e c i).comp E.symm.toLinearMap) (quadricChartPoint j x)
  rw [coordinateViaLinearPolynomial, aeval_comp_coordinates, funext (evaluateChartPoint j x),
    linearCoordinateEquationEval]

private theorem dehomogenizeChartPoint {R : Type*} [CommRing R] [Algebra ℂ R]
    (j : Fin 2) (x : Fin 2 → R) (G : MvPolynomial (Fin 3) ℂ) :
    aeval (quadricChartPoint j x) (rename Fin.succ G) = aeval x (TauCeti.dehomogenize (2 : Fin 3) G) := by
  have coordinates : quadricChartPoint j x ∘ Fin.succ = (2 : Fin 3).insertNth 1 x := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename,coordinates,TauCeti.aeval_dehomogenize]

set_option maxHeartbeats 1250000 in
/-- On either integral quadric chart the two affine parameters generate the
actual birational left function field, and the time pencil is primitive in their polynomial ring. -/
theorem quadricAffineChartPencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (bir : blockField D.a = ⊤) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (j : Fin 2) (E : W ≃ₗ[ℂ] W) (model : ∀ w, quadricChartForm j (E w) = aeval w F) :
    ∃ (p : Fin 2 → K) (s : K) (N L : A), AlgebraicIndependent ℂ p ∧
      IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧ s ≠ 0 ∧ L ≠ 0 ∧ IsRelPrime N L ∧
      aeval p N = D.n * aeval p L ∧
      ∀ i, aeval p (quadricChartCoordinate j e c E i) = s*D.a i := by
  let U := cubicCommonPlaneCoordinates e
  let a := D.a ∘ U
  let T (j : Fin 4) := linearCoordinateEquation ((LinearMap.proj j).comp E.toLinearMap)
  let z (j : Fin 4) : K := aeval a (T j)
  have applyT (w : W) : (fun j => aeval w (T j)) = E w := by
    funext j
    exact linearCoordinateEquationEval _ _
  have TH (j : Fin 4) : (T j).IsHomogeneous 1 := fibreCentreLinearEquationHom _
  have fzero : aeval a F = 0 := by
    have zero := (kernel F).mpr dvd_rfl
    rw [fibreCentreRayHomogeneous _ _ _ hom,mul_eq_zero,Polynomial.C_eq_zero] at zero
    exact zero.resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
  have detEq : T 0*T 3-T 1*T (Fin.castSucc j).succ = F := by
    apply MvPolynomial.funext
    intro w
    rw [← aeval_eq_eval]
    simpa only [map_sub,map_mul,quadricChartForm_apply,← applyT w] using model w
  have detZ : z 0*z 3=z 1*z (Fin.castSucc j).succ := by
    apply sub_eq_zero.mp
    change (aeval a) (T 0)*(aeval a) (T 3)-(aeval a) (T 1)*(aeval a) (T (Fin.castSucc j).succ)=0
    rwa [←map_mul,←map_mul,←map_sub,detEq]
  have onPoint (x : Fin 2 → ℂ) : aeval (E.symm (quadricChartPoint j x)) F = 0 := by
    rw [← model,E.apply_symm_apply,quadricChartForm_apply]
    fin_cases j <;> simp [quadricChartPoint]
  have vanish (G : P) (m : ℕ) (hG : G.IsHomogeneous m) (zero : aeval z G = 0)
      (x : Fin 2 → ℂ) : aeval (quadricChartPoint j x) G = 0 := by
    have hPull : (aeval T G).IsHomogeneous m := by simpa only [one_mul] using hG.aeval T TH
    have zPull : aeval a (aeval T G) = 0 := (aeval_comp_coordinates a T G).trans zero
    have div : F ∣ aeval T G := (kernel _).mp (by
      rw [fibreCentreRayHomogeneous _ _ _ hPull,zPull,Polynomial.C_0,zero_mul])
    have atPoint : aeval (E.symm (quadricChartPoint j x)) (aeval T G) = 0 := by
      obtain ⟨J,hJ⟩ := div
      rw [hJ,map_mul,onPoint x,zero_mul]
    rw [aeval_comp_coordinates,applyT,E.apply_symm_apply] at atPoint
    exact atPoint
  have pivot : z 3 ≠ 0 := by
    intro h
    have res := vanish (X 3) 1 (isHomogeneous_X ℂ _) ((aeval_X z 3).trans h) (0 : Fin 2 → ℂ)
    rw [aeval_X] at res
    exact one_ne_zero res
  let p : Fin 2 → K := ![z 1/z 3,z 2/z 3]
  have normalized : quadricChartPoint j p = (z 3)⁻¹ • z := by
    funext i
    fin_cases i
    · change (z 1/z 3)*p j = (z 3)⁻¹*z 0
      rw [show p j = z (Fin.castSucc j).succ/z 3 by fin_cases j <;> rfl,
        ← mul_div_mul_comm,← detZ,mul_div_mul_right _ _ pivot,div_eq_inv_mul]
    · exact div_eq_inv_mul ..
    · exact div_eq_inv_mul ..
    · change 1 = (z 3)⁻¹*z 3
      exact (inv_mul_cancel₀ pivot).symm
  have independent : AlgebraicIndependent ℂ p := by
    apply (injective_iff_map_eq_zero (aeval p : A →ₐ[ℂ] K)).mpr
    intro H zero
    obtain ⟨G,hG,chart⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq (2 : Fin 3)
      (p := H) le_rfl
    let G' := rename Fin.succ G
    have hG' : G'.IsHomogeneous H.totalDegree := hG.rename_isHomogeneous
    have atNorm : aeval (quadricChartPoint j p) G' = 0 := by
      change aeval (quadricChartPoint j p) (rename Fin.succ G) = 0
      rw [dehomogenizeChartPoint,chart,zero]
    rw [normalized,hG'.aeval_smul_of_algebra,smul_eq_mul] at atNorm
    have atZ := (mul_eq_zero.mp atNorm).resolve_left (pow_ne_zero _ (inv_ne_zero pivot))
    apply MvPolynomial.funext
    intro t
    have geom := vanish G' _ hG' atZ t
    change aeval (quadricChartPoint j t) (rename Fin.succ G) = 0 at geom
    rw [dehomogenizeChartPoint,chart] at geom
    simpa only [← aeval_eq_eval,map_zero] using geom
  let R (i : Fin 5) : P := linearCoordinateEquation
    ((quadricLeftLinearCoordinate e c i).comp E.symm.toLinearMap)
  have RH (i : Fin 5) : (R i).IsHomogeneous 1 := fibreCentreLinearEquationHom _
  have evaluateR (w : W) (i : Fin 5) : aeval w (R i) = cubicCommonSpaceLift e c (E.symm w) i :=
    linearCoordinateEquationEval _ _
  have oldCoordinates (i : Fin 5) : aeval z (R i) = D.a i := by
    have inverse : aeval T (R i) = cubicCommonSpaceLift e c (X : Fin 4 → P) i := by
      apply MvPolynomial.funext
      intro w
      rw [← aeval_eq_eval,aeval_comp_coordinates,applyT,evaluateR,E.symm_apply_apply]
      have value := congrFun (cubicCommonSpaceLiftMap (aeval w) e c (X : Fin 4 → P)) i
      have comp : (aeval w : P →ₐ[ℂ] ℂ) ∘ X = w := funext (aeval_X w)
      rw [comp] at value
      exact value.symm
    rw [← aeval_comp_coordinates a T (R i),inverse]
    have comp := congrFun (cubicCommonSpaceLiftMap (aeval a) e c (X : Fin 4 → P)) i
    have val : (aeval a : P →ₐ[ℂ] K) ∘ X = a := funext (aeval_X a)
    rw [val,cubicCommonSpaceLiftReconstruct e c live D.a (by
      simpa only [Algebra.smul_def] using relation)] at comp
    exact comp
  let Coo := quadricChartCoordinate j e c E
  have actual (i : Fin 5) : aeval p (Coo i) = (z 3)⁻¹ * D.a i := by
    rw [show Coo i = aeval (quadricChartPoint j (X : Fin 2 → A)) (R i) from
      coordinateViaLinearPolynomial j e c E i, aeval_comp_coordinates,funext (evaluateChartPoint j p),
      normalized,(RH i).aeval_smul_of_algebra,oldCoordinates,smul_eq_mul,pow_one]
  let H := IntermediateField.adjoin ℂ (Set.range p)
  have generates : H = ⊤ := by
    apply top_unique
    rw [← bir]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have inH (G : A) : aeval p G ∈ H := by
      let y (j : Fin 2) : H := ⟨p j,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self j)⟩
      have value : H.val (aeval y G) = aeval p G := by rw [comp_aeval_apply]; rfl
      exact value ▸ (aeval y G).property
    have denom : aeval p (Coo 0) = (z 3)⁻¹ := by rw [actual,D.normalized.1,mul_one]
    have inside := H.div_mem (inH (Coo i)) (inH (Coo 0))
    rwa [actual,denom,mul_comm, mul_div_cancel_right₀ _ (inv_ne_zero pivot)] at inside
  let evalP : A →ₐ[ℂ] K := aeval p
  let _ : Algebra A K := evalP.toRingHom.toAlgebra
  let _ : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr independent
  let _ : IsFractionRing A K := IsFractionRing.of_field A K (fun x => by
    have mem : x ∈ IntermediateField.adjoin ℂ (Set.range p) := by
      change x ∈ H
      rw [generates]
      exact IntermediateField.mem_top
    obtain ⟨n,l,h⟩ := (IntermediateField.mem_adjoin_range_iff ℂ p x).mp mem
    exact ⟨n,l,h⟩)
  obtain ⟨N,L,rel,ratio⟩ := IsFractionRing.exists_reduced_fraction A D.n
  have value := (IsLocalization.mk'_spec K N L).symm.trans (congrArg (fun z => z*algebraMap A K L) ratio)
  exact ⟨p,(z 3)⁻¹,N,L,independent,generates,inv_ne_zero pivot,
    mem_nonZeroDivisors_iff_ne_zero.mp L.property,rel,value,actual⟩

private theorem splitChartCoordinate (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (E : W ≃ₗ[ℂ] W)
    (u v k : Fin 5 → ℂ)
    (coordinates : ∀ i (x : Fin 2 → ℂ),
      cubicCommonSpaceLift e c (E.symm (affineSegrePoint x)) i = k i*(x 0-u i)*(x 1-v i))
    (i : Fin 5) :
    quadricChartCoordinate 1 e c E i = C (k i)*(X 0-C (u i))*(X 1-C (v i)) := by
  apply MvPolynomial.funext
  intro x
  rw [← aeval_eq_eval,quadricChartCoordinateValue,chartPointOne]
  simpa only [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply]
    using coordinates i x

/-- The split chart uses the same time pencil with the two linear factors of
each original coordinate made explicit. -/
theorem quadricAffineTimePencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (bir : blockField D.a = ⊤) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (live : c (e 3) ≠ 0)
    (relation : ∑ k,c k • D.a k = 0) (F : P) (hom : F.IsHomogeneous 2)
    (kernel : ∀ G, fibreCentreRayMap (D.a ∘ cubicCommonPlaneCoordinates e) G = 0 ↔ F ∣ G)
    (E : W ≃ₗ[ℂ] W) (model : ∀ w, quadricSegreForm (E w) = aeval w F)
    (u v k : Fin 5 → ℂ)
    (coords : ∀ i (x : Fin 2 → ℂ),
      cubicCommonSpaceLift e c (E.symm (affineSegrePoint x)) i = k i*(x 0-u i)*(x 1-v i)) :
    ∃ (p : Fin 2 → K) (s : K) (N L : A), AlgebraicIndependent ℂ p ∧
      IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧ s ≠ 0 ∧ L ≠ 0 ∧ IsRelPrime N L ∧
      aeval p N = D.n * aeval p L ∧
      ∀ i, aeval p (C (k i)*(X 0-C (u i))*(X 1-C (v i))) = s*D.a i := by
  obtain ⟨p,s,N,L,ind,gen,snz,lnz,coprime,time,actual⟩ :=
    quadricAffineChartPencil D bir e c live relation F hom kernel 1 E model
  refine ⟨p,s,N,L,ind,gen,snz,lnz,coprime,time,fun i => ?_⟩
  simpa only [splitChartCoordinate e c E u v k coords] using actual i

private def segreShear (s t : ℂ) : W →ₗ[ℂ] W where
  toFun w := ![w 0, w 1-t*w 0, w 2-s*w 0, w 3-t*w 2-s*w 1+s*t*w 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

private theorem segreShearBack (s t : ℂ) (w : W) : segreShear (-s) (-t) (segreShear s t w) = w := by
  funext i
  fin_cases i <;> simp [segreShear]; ring

private def segreShearEquiv (s t : ℂ) : W ≃ₗ[ℂ] W where
  toLinearMap := segreShear s t
  invFun := segreShear (-s) (-t)
  left_inv := segreShearBack s t
  right_inv := fun w => by
    change segreShear s t (segreShear (-s) (-t) w) = w
    simpa only [neg_neg] using segreShearBack (-s) (-t) w

private theorem segreShearPreserves (s t : ℂ) (w : W) :
    quadricSegreForm (segreShear s t w) = quadricSegreForm w := by
  simp [quadricSegreForm_apply,segreShear]
  ring

private theorem segreShearNormalizes (s t : ℂ) (x : Fin 2 → ℂ) :
    segreShear s t (quadricSegreVector (quadricRulingParameter s (x 0)) (quadricRulingParameter t (x 1))) =
      affineSegrePoint x := by
  funext i
  fin_cases i <;> simp [segreShear,quadricSegreVector,quadricRulingParameter,quadricAffineSegrePoint,
    Pi.add_apply,smul_eq_mul] <;> ring

/-- The original left coordinates span the four chart polynomials. -/
theorem quadricChartCoordinateSpan (j : Fin 2) (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ)
    (E : W ≃ₗ[ℂ] W) (k : Fin 4) :
    quadricChartPoint j (X : Fin 2 → A) k ∈ Submodule.span ℂ (Set.range (quadricChartCoordinate j e c E)) := by
  let B := Pi.basisFun ℂ (Fin 4)
  let U := cubicCommonPlaneCoordinates e
  let A₀ := quadricChartCoordinate j e c E
  have atPoint (x : Fin 2 → ℂ) (i : Fin 4) :
      aeval x (A₀ (U i)) = E.symm (quadricChartPoint j x) i := by
    rw [show A₀ = quadricChartCoordinate j e c E from rfl, quadricChartCoordinateValue]
    exact congrFun (cubicCommonSpaceLiftProjection e c (E.symm (quadricChartPoint j x))) i
  let c₀ (i : Fin 4) := E (B i) k
  have express : ∑ i, c₀ i • A₀ (U i) = quadricChartPoint j (X : Fin 2 → A) k := by
    apply MvPolynomial.funext
    intro x
    rw [← aeval_eq_eval,map_sum]
    simp only [map_smul,atPoint,c₀,smul_eq_mul]
    have repr := congrArg (fun w : W => E w k) (B.sum_repr (E.symm (quadricChartPoint j x)))
    have identity : ∑ i, E (B i) k * E.symm (quadricChartPoint j x) i = quadricChartPoint j x k := by
      calc
        _ = ∑ i, E.symm (quadricChartPoint j x) i * E (B i) k := sum_congr rfl fun i _ => mul_comm _ _
        _ = _ := by
          simpa only [B,Pi.basisFun_repr,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
            E.apply_symm_apply] using repr
    rw [identity]
    fin_cases k <;> simp [quadricChartPoint]
  rw [← express]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (U i))))

private theorem affineSegreCoordinateSpan (e : Equiv.Perm (Fin 5)) (c : Fin 5 → ℂ) (E : W ≃ₗ[ℂ] W)
    (u v k : Fin 5 → ℂ)
    (coords : ∀ i (x : Fin 2 → ℂ),
      cubicCommonSpaceLift e c (E.symm (affineSegrePoint x)) i = k i*(x 0-u i)*(x 1-v i))
    (i : Fin 4) :
    affineSegrePoint (X : Fin 2 → A) i ∈ Submodule.span ℂ
      (Set.range (fun i : Fin 5 => C (k i)*(X 0-C (u i))*(X 1-C (v i)) : Fin 5 → A)) := by
  simpa only [chartPointOne,funext (splitChartCoordinate e c E u v k coords)] using
    quadricChartCoordinateSpan 1 e c E i

/-- In the case (c=1), all ten ruling lines are finite in one affine
model over the actual left function field, and the primitive representative
of time is formed in the polynomial ring of those two parameters. -/
theorem quadricTimeFixedAffinePencil {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (full : fullProjections D 2) (degree : projectedDegree D.a 2 2) (bir : blockField D.a = ⊤)
    {d : ℕ → ℕ} (mixed : MixedDegrees D 2 d) (bad : Set ℂ) (finite : bad.Finite)
    (fixed : ∀ z ∉ bad, ∀ i : Fin 5, branchTimeCoordinateLeft D z i = 1) :
    ∃ (p : Fin 2 → K) (s : K) (N L : A) (u v k : Fin 5 → ℂ), AlgebraicIndependent ℂ p ∧
      IntermediateField.adjoin ℂ (Set.range p) = ⊤ ∧ s ≠ 0 ∧ L ≠ 0 ∧ IsRelPrime N L ∧
      Function.Injective u ∧ Function.Injective v ∧ (∀ i, k i ≠ 0) ∧
      aeval p N = D.n * aeval p L ∧
      (∀ i, aeval p (C (k i)*(X 0 - C (u i))*(X 1 - C (v i))) = s*D.a i) ∧
      ∀ j, affineSegrePoint (X : Fin 2 → A) j ∈ Submodule.span ℂ
        (Set.range (fun i : Fin 5 => C (k i)*(X 0 - C (u i))*(X 1 - C (v i)) : Fin 5 → A)) := by
  let e := Equiv.refl (Fin 5)
  obtain ⟨c,F,Q,f,A₁,A₂,live,relation,hom,_,kernel,form,liveFactors,product⟩ :=
    quadricTimeFixedRulingFactors D full degree mixed bad finite fixed e
  obtain ⟨a,b,u,v,k,one,two,knz,affine⟩ := quadricRulingAffineCoordinates D full degree e c live
    relation F hom kernel Q form f A₁ A₂ liveFactors product
  let E := f.toLinearEquiv.trans (segreShearEquiv a b)
  have model (w : W) : quadricSegreForm (E w) = aeval w F :=
    (segreShearPreserves a b (f w)).trans ((f.map_app w).trans (form w))
  have coords (i : Fin 5) (x : Fin 2 → ℂ) :
      cubicCommonSpaceLift e c (E.symm (affineSegrePoint x)) i = k i*(x 0-u i)*(x 1-v i) := by
    let z := quadricSegreVector (quadricRulingParameter a (x 0)) (quadricRulingParameter b (x 1))
    have transform : E.symm (affineSegrePoint x) = f.symm z := by
      apply E.injective
      rw [E.apply_symm_apply]
      change affineSegrePoint x = segreShear a b (f.toLinearEquiv (f.toLinearEquiv.symm z))
      rw [f.toLinearEquiv.apply_symm_apply]
      exact (segreShearNormalizes a b x).symm
    rw [transform]
    exact affine i (x 0) (x 1)
  obtain ⟨p,s,N,L,ind,gen,nzs,nzL,rel,time,actual⟩ := quadricAffineTimePencil D bir e c (live _) relation
    F hom kernel E model u v k coords
  exact ⟨p,s,N,L,u,v,k,ind,gen,nzs,nzL,rel,one,two,knz,time,actual,
    affineSegreCoordinateSpan e c E u v k coords⟩

end
end SquareFreeQuintic
