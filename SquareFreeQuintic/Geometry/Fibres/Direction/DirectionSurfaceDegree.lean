/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Direction.DirectionFibreDegree
public import SquareFreeQuintic.Geometry.Fibres.Cofactor.CofactorSurfaceDegree
import Mathlib.Tactic

/-! The cofactor self-intersection over the left curve. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial Filter Finset TauCeti TauCeti.AlgebraicGeometry
open scoped Topology Pointwise
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Uses the original graph. Fixing its left block gives
ruling coordinates (vⱼ/vᵢ²)(X−θᵢ); their products
give the full Hilbert function in diagonal bidegrees. -/
theorem directionDiagonalPolynomialHilbert (D : Branch K)
    (dim : Algebra.trdeg ℂ (blockField D.a) < Algebra.trdeg ℂ K) (k : ℕ) :
    let F := blockField D.a
    let v := projectedCurveCoordinate D.a (fun i => (D.unitCoords i).1)
    let W := Submodule.span ℂ (Set.range (rulingCoordinateRow D.θ v 2))
    biHilbert D.a D.b k k = Module.finrank ℂ (W^k : Submodule ℂ F[X]) := by
  intro F v W
  let z := D.n - algebraMap ℂ K (D.θ 0)
  have zn : z ≠ 0 := by
    intro eqn
    have inc := D.incidence 1
    change z * D.a 1^2*D.b 1 = _ at inc
    rw [eqn,zero_mul,zero_mul] at inc
    have h := (sub_eq_zero.mp eqn).symm.trans (sub_eq_zero.mp inc.symm)
    exact (by decide : (0:Fin 5) ≠ 1) (D.distinct ((algebraMap ℂ K).injective h))
  have ident (i) : D.b i = (D.n-algebraMap ℂ K (D.θ i))/(z*D.a i^2) := by
    apply (eq_div_iff (mul_ne_zero zn (pow_ne_zero _ (D.unitCoords i).1))).mpr
    rw [mul_comm]
    exact D.incidence i
  have tr : Transcendental F D.n := by
    intro hn
    apply directionFibreTranscendental D dim
    rw [ident]
    let T := algebraicClosure F K
    have a : D.a 1 ∈ T := T.algebraMap_mem (⟨_,IntermediateField.subset_adjoin ℂ _ ⟨1,rfl⟩⟩ : F)
    have c (u : ℂ) : algebraMap ℂ K u ∈ T := T.algebraMap_mem (algebraMap ℂ F u)
    have n : D.n ∈ T := mem_algebraicClosure_iff.mpr hn
    exact mem_algebraicClosure_iff.mp (T.div_mem (T.sub_mem n (c _))
      (T.mul_mem (T.sub_mem n (c _)) (T.toSubalgebra.pow_mem a 2)))
  let f := (aeval (R := F) D.n).restrictScalars ℂ
  have right (i) : f (C (v i:F)) = 1*D.a i := by
    change aeval D.n (C _ : F[X]) = _
    rw [aeval_C,one_mul]
    rfl
  have left (i) : f (C ((v i:F)^2)⁻¹ * (X-C (algebraMap ℂ F (D.θ i)))) = z*D.b i := by
    change aeval D.n (_ : F[X]) = _
    simp only [map_mul,map_sub,aeval_C,aeval_X,map_inv₀,map_pow]
    change (D.a i^2)⁻¹*(D.n-algebraMap ℂ K (D.θ i)) = z*D.b i
    rw [ident]
    field_simp [zn,(D.unitCoords i).1]
  have eqn := rulingPolynomialHilbert D.θ v 2 f (transcendental_iff_injective.mp tr)
    D.b D.a z zn left right k
  convert eqn using 1
  rw [biHilbert,biHilbert,biMonomialSpanPowers,biMonomialSpanPowers,mul_comm]

/-- All three mixed coefficients over the actual left curve. The
common pole divisor of its normalized coordinates has degree e. -/
theorem directionSurfaceSelfIntersection (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (ha : projectedDegree D.a 1 e) (hm : MixedDegrees D 2 d) :
    let hF := projectedCurveFunctionField D.a ha
    let v := projectedCurveCoordinate D.a (fun i => (D.unitCoords i).1)
    let m := sortedCoordinateOrders hF v
    d 0 = 0 ∧ d 1 = e ∧ d 2 + 4*e = 2*∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1) := by
  intro hF v m
  let F := blockField D.a
  let E := coordinatePoleDivisor hF v
  let Δ := (2:ℕ) • cofactorMinorDivisor hF v - (2:ℕ) • E
  let f := rulingCoordinateRow D.θ v 2
  obtain ⟨ed,_,_,_,off,_⟩ := projectedCurveOrderData D.a (fun i => (D.unitCoords i).1) D.normalized.1 e ha
  have orders (P : Place ℂ F) : IsLeast
      {z : ℤ | ∃ i j, rulingDet (f i) (f j) ≠ 0 ∧ P.ord (rulingDet (f i) (f j)) = z}
      (-Δ.coeff P) := by
    have eqn := rulingCoordinateMinorOrders hF D.θ D.distinct v 2 P
    convert eqn using 1
    · rfl
    · change -(((2:ℕ) • cofactorMinorDivisor hF v - (2:ℕ) • E).coeff P) = _
      rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_nsmul,rulingOrderDivisorCoeff hF v off P]
      push_cast
      dsimp only [E]
      ring
  have gen : IntermediateField.adjoin ℂ (Set.range (fun i => (v i:F))) = ⊤ := by
    apply IntermediateField.lift_injective F
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
    rfl
  obtain ⟨w,hw,x,lead,root,det,non,tight,curve⟩ := rulingCoordinateSectionDegree hF D.θ D.distinct
    v 2 (Subtype.ext D.normalized.1) gen Δ orders
  have small (i) : (f i).natDegree ≤ 1 := by dsimp only [f,rulingCoordinateRow]; compute_degree
  have bound (i j) : rulingDet (f i) (f j) ∈ riemannRochSpace Δ := by
    by_cases z : rulingDet (f i) (f j) = 0
    · rw [z]; exact Submodule.zero_mem _
    · exact (mem_riemannRochSpace_iff_neg_le_ord z).mpr (fun P => (orders P).2 ⟨i,j,z,rfl⟩)
  have dim : Algebra.trdeg ℂ F < Algebra.trdeg ℂ K := by rw [ha.1,hD]; norm_num
  have ray := hm 1 1 (by decide) (by decide)
  simp only [Nat.cast_one,mul_one,one_mul,Nat.factorial] at ray
  simp_rw [directionDiagonalPolynomialHilbert D dim] at ray
  have eqn := rulingHilbertDegree (0,0) hF Δ f small hw lead root det non tight bound curve _ ray
  obtain ⟨pure,mix⟩ := directionFibreMixedDegrees D 1 e d hD ha hm
  refine ⟨pure,mix,?_⟩
  let total := ∑ P ∈ coordinateZeroSupport hF v, (m P 0+m P 1)
  change Divisor.degree E = (e:ℤ) at ed
  have degree : Divisor.degree Δ = (2:ℤ)*(total:ℤ)-2*e := by
    rw [show Δ = _ from rfl,map_sub,map_nsmul,map_nsmul,ed,rulingOrderDivisorDegree]
    norm_num [total,m,nsmul_eq_mul]
  rw [degree] at eqn
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,pure,mix] at eqn
  change d 2+4*e = 2*total
  exact_mod_cast (by linarith : (d 2:ℝ)+4*e = 2*total)

/-- The low-degree specializations following. For degree at most
two J² is exactly 6e. For degree three the bound is 3 J² ≥ 8e. -/
theorem directionSurfaceSmallDegree (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (ha : projectedDegree D.a 1 e) (hm : MixedDegrees D 2 d) :
    (e ≤ 2 → d 2 = 6*e) ∧ (e = 3 → 8*e ≤ 3*d 2) := by
  classical
  let hF := projectedCurveFunctionField D.a ha
  let v := projectedCurveCoordinate D.a (fun i => (D.unitCoords i).1)
  let m := sortedCoordinateOrders hF v
  let S := coordinateZeroSupport hF v
  obtain ⟨_,_,sorted,_,_,total⟩ := projectedCurveOrderData D.a (fun i => (D.unitCoords i).1) D.normalized.1 e ha
  have self := (directionSurfaceSelfIntersection D e d hD ha hm).2.2
  change d 2+4*e = 2*∑ P ∈ S, (m P 0+m P 1) at self
  change (∑ P ∈ S, ∑ i, m P i) = 5*e at total
  have tail (P : Place ℂ (blockField D.a)) (j : Fin 5) (hj : e ≤ j.val) : m P j = 0 := by
    let a (i : Fin 5) := ((Divisor.principal hF (v i)+coordinatePoleDivisor hF v).coeff P).toNat
    have orig : (univ.filter (fun i => 0 < a i)).card ≤ e := by
      have bound := directionCurveCoordinateZeros D e ha P
      simpa [a,hF,v] using bound
    have same : (univ.filter (fun i => 0 < m P i)).card = (univ.filter (fun i => 0 < a i)).card := by
      rw [card_filter,card_filter]
      exact Equiv.sum_comp (Tuple.sortDesc a) (fun i => if 0 < a i then 1 else 0)
    by_contra! pos
    have incl : (univ.filter (fun i : Fin 5 => i ≤ j)) ⊆ univ.filter (fun i => 0 < m P i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(Nat.pos_of_ne_zero pos).trans_le (sorted P (mem_filter.mp hi).2)⟩
    have card : (univ.filter (fun i : Fin 5 => i ≤ j)).card = j.val+1 := by fin_cases j <;> decide
    have le := card_le_card incl
    omega
  constructor
  · intro small
    have eqn (P : Place ℂ (blockField D.a)) : ∑ i, m P i = m P 0+m P 1 := by
      simp [Fin.sum_univ_five,tail P 2 (by omega),tail P 3 (by omega),tail P 4 (by omega)]
    simp_rw [eqn] at total
    omega
  · intro three
    have point (P : Place ℂ (blockField D.a)) (_ : P ∈ S) :
        2*(∑ i, m P i) ≤ 3*(m P 0+m P 1) := by
      have l := sorted P (by decide : (0:Fin 5) ≤ 2)
      have r := sorted P (by decide : (1:Fin 5) ≤ 2)
      change m P 2 ≤ m P 0 at l
      change m P 2 ≤ m P 1 at r
      simp only [Fin.sum_univ_five,tail P 3 (by omega),tail P 4 (by omega),add_zero]
      omega
    have bound := sum_le_sum point
    rw [← mul_sum,← mul_sum,total] at bound
    omega

/-- The t=1 volume inputs used for left base curves. -/
theorem directionSurfaceWindowVolume (D : Branch K) (e : ℕ) (d : ℕ → ℕ)
    (hD : Algebra.trdeg ℂ K = 2) (ha : projectedDegree D.a 1 e) (hm : MixedDegrees D 2 d) :
    (e ≤ 2 → mixedVolume 2 d 1 1 = 8*e) ∧ (e = 3 → 14 ≤ mixedVolume 2 d 1 1) := by
  obtain ⟨pure,mix⟩ := directionFibreMixedDegrees D 1 e d hD ha hm
  obtain ⟨small,three⟩ := directionSurfaceSmallDegree D e d hD ha hm
  norm_num [mixedVolume,Finset.sum_range_succ,Nat.choose,pure,mix]
  constructor
  · intro he
    rw [small he]
    push_cast
    ring
  · rintro rfl
    have bd := three rfl
    have h : (8:ℝ) ≤ d 2 := by exact_mod_cast (by omega : 8 ≤ d 2)
    push_cast
    linarith

end
end SquareFreeQuintic
