/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalWronskian
public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticFibres
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.RatFunc.Transcendental
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! The ramification budget and distinct geometric poles on the quadratic endpoint. -/

@[expose] public section
namespace SquareFreeQuintic
open Finset Polynomial TauCeti TauCeti.AlgebraicGeometry
noncomputable section

private theorem shiftedOrder (c : ℂ) (P : Place ℂ (RatFunc ℂ)) :
    P.ord (RatFunc.X-RatFunc.C c)+(WeilDivisor.ofPoint (Place.infty ℂ)).coeff P=
      (WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C c))).coeff P := by
  have eqn := congrArg (fun Z : Divisor ℂ (RatFunc ℂ) => Z.coeff P)
    (Divisor.principal_irreducible (irreducible_X_sub_C c))
  simp only [Divisor.coeff_principal,Units.val_mk0,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
    natDegree_X_sub_C,one_smul,WeilDivisor.coeff_sub] at eqn
  omega

private theorem localTimeOrders {K : Type} [Field K] [Algebra ℂ K]
    [Algebra (RatFunc ℂ) K] [IsScalarTower ℂ (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]
    (hF : IsFunctionField ℂ K) (D : Branch K) (tr : Transcendental ℂ D.n)
    (time : algebraMap (RatFunc ℂ) K RatFunc.X=D.n)
    (fibres : ∀ i,curveProductZeros D hF i=Divisor.principal hF (Units.mk0 _ (curveTimeAvoidsRoots D i))+
      Divisor.poles hF (Units.mk0 D.n tr.ne_zero)) (P : Place ℂ K) :
    let Q := P.restrict ℂ (RatFunc ℂ)
    let m := (Place.ramificationIdx (RatFunc ℂ) P:ℤ)
    (Divisor.poles hF (Units.mk0 D.n tr.ne_zero)).coeff P=m*(WeilDivisor.ofPoint (Place.infty ℂ)).coeff Q ∧
    ∀ i,(curveProductZeros D hF i).coeff P=m*(WeilDivisor.ofPoint
      (Place.adicOfIrreducible (irreducible_X_sub_C (D.θ i)))).coeff Q := by
  intro Q m
  let R := RatFunc ℂ
  have pole : (Divisor.poles hF (Units.mk0 D.n tr.ne_zero)).coeff P=m*(WeilDivisor.ofPoint (Place.infty ℂ)).coeff Q := by
    rw [←Divisor.poles_X,Divisor.coeff_poles,Divisor.coeff_poles,Units.val_mk0,Units.val_mk0,←time,
      Place.ord_algebraMap_restrict ℂ R P]
    change max (-(m*Q.ord RatFunc.X)) 0=m*max (-Q.ord RatFunc.X) 0
    rw [mul_max_of_nonneg _ _ (by dsimp [m]; positivity),mul_zero,mul_neg]
  refine ⟨pole,fun i => ?_⟩
  have mapped : algebraMap R K (RatFunc.X-RatFunc.C (D.θ i))=D.n-algebraMap ℂ K (D.θ i) := by
    rw [map_sub,time,←RatFunc.algebraMap_eq_C,←IsScalarTower.algebraMap_apply]
  rw [fibres,WeilDivisor.coeff_add,Divisor.coeff_principal,Units.val_mk0,←mapped,
    Place.ord_algebraMap_restrict ℂ R P,pole,←mul_add,shiftedOrder]

/-- The finite fibres and the pole fibre together account for at least
10 + degree(n) - #poles of the ramification divisor on the original curve. -/
theorem curveQuadraticRamification {K : Type} [Field K] [Algebra ℂ K] (D : Branch K) (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (two : d 0=2) (small : d 1≤3) (hF : IsFunctionField ℂ K) :
    ∃ tr : Transcendental ℂ D.n,
      letI := ratFuncAlgebraOfTranscendental tr
      letI := isScalarTower_ratFuncAlgebraOfTranscendental tr
      letI := isFunctionField_iff_functionField.mp hF
      let L := Divisor.poles hF (Units.mk0 D.n tr.ne_zero)
      Divisor.degree L=4+(d 1:ℤ) ∧
      10+Divisor.degree L-(L.support.card:ℤ)≤Divisor.degree (Divisor.tameDifferent ℂ K (IsFunctionField.ratFunc ℂ)) := by
  classical
  obtain ⟨tr,degree,fibres⟩ := curveQuadraticTimeFibres D rank d mixed two small hF
  refine ⟨tr,degree,?_⟩
  let L := Divisor.poles hF (Units.mk0 D.n tr.ne_zero)
  let _ := ratFuncAlgebraOfTranscendental tr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental tr
  let _ := isFunctionField_iff_functionField.mp hF
  let time := algebraMap_ratFuncAlgebraOfTranscendental_X tr
  let R := RatFunc ℂ
  let A i := curveSectionZeros hF (fun j => Units.mk0 (D.a j) (D.unitCoords j).1) i
  let B i := curveSectionZeros hF (fun j => Units.mk0 (D.b j) (D.unitCoords j).2) i
  let Z : Divisor ℂ K := ∑ P∈L.support,WeilDivisor.ofPoint P
  let T := Divisor.tameDifferent ℂ K (IsFunctionField.ratFunc ℂ)
  let v (i) := Place.adicOfIrreducible (irreducible_X_sub_C (D.θ i))
  have distinct : Function.Injective v := Place.adicOfIrreducible_X_sub_C_injective.comp D.distinct
  have effA (i) : 0≤A i := coordinateEffective hF _ i
  have effB (i) : 0≤B i := coordinateEffective hF _ i
  have bound : (∑ i,A i)+L-Z≤T := by
    apply WeilDivisor.le_iff.mpr
    intro P
    let Q := P.restrict ℂ R
    let m := (Place.ramificationIdx R P:ℤ)
    have pos : 0 < m := by dsimp only [m]; exact_mod_cast Place.ramificationIdx_pos R P
    obtain ⟨pole,row⟩ := localTimeOrders hF D tr time fibres P
    change L.coeff P=m*(WeilDivisor.ofPoint (Place.infty ℂ)).coeff Q at pole
    have w (i) : 2*(A i).coeff P+(B i).coeff P=m*(WeilDivisor.ofPoint (v i)).coeff Q := row i
    have zero (i) (ne : Q≠v i) : (A i).coeff P=0 := by
      have h := w i
      rw [WeilDivisor.coeff_ofPoint_of_ne ne,mul_zero] at h
      have a := WeilDivisor.coeff_nonneg (effA i) P
      have b := WeilDivisor.coeff_nonneg (effB i) P
      omega
    have z : Z.coeff P=if P∈L.support then 1 else 0 := WeilDivisor.coeff_sum_ofPoint _ _
    rw [WeilDivisor.coeff_sub,WeilDivisor.coeff_add,show (∑ i,A i).coeff P=∑ i,(A i).coeff P from Finsupp.finsetSum_apply _ _ _,z,Divisor.coeff_tameDifferent]
    change (∑ i,(A i).coeff P)+L.coeff P-(if P∈L.support then 1 else 0)≤ m-1
    by_cases inf : Q=Place.infty ℂ
    · rw [inf,WeilDivisor.coeff_ofPoint_self,mul_one] at pole
      have member := WeilDivisor.mem_support_iff.mpr (pole.trans_ne pos.ne')
      rw [ite_eq_left member,pole,sum_eq_zero (fun i _ => zero i (inf ▸ (Place.adicOfIrreducible_ne_infty _).symm)),zero_add]
    · rw [WeilDivisor.coeff_ofPoint_of_ne inf,mul_zero] at pole
      have outside := fun h => (WeilDivisor.mem_support_iff.mp h) pole
      rw [ite_eq_right outside,pole,add_zero,sub_zero]
      by_cases hit : ∃ i,Q=v i
      · obtain ⟨i,hi⟩ := hit
        rw [sum_eq_single i (fun j _ ne => zero j (fun hj => ne (distinct (hj.symm.trans hi)))) (by simp)]
        have eqn := w i
        rw [hi,WeilDivisor.coeff_ofPoint_self,mul_one] at eqn
        have b := WeilDivisor.coeff_nonneg (effB i) P
        omega
      · rw [sum_eq_zero (fun i _ => zero i (fun eqn => hit ⟨i,eqn⟩))]
        omega
  have cap := Divisor.degree_le_of_le bound
  obtain ⟨_,da,_⟩ := curveBlockPoleDegrees D rank d mixed
  have degA (i) : Divisor.degree (A i)=2 := by
    simp [A,curveSectionZeros,Divisor.degree_principal,da,two]
  have degZ : Divisor.degree Z=(L.support.card:ℤ) := by
    simp [Z,Divisor.degree_ofPoint,fun P : Place ℂ K => P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  rw [map_sub,map_add,map_sum,degZ] at cap
  simp only [degA,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cap
  exact cap

/-- The denominator of the time map has at least six distinct geometric
poles in bidegree (2,2), and at least five in bidegree (2,3). -/
theorem curveQuadraticGeometricPoles {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) (hF : IsFunctionField ℂ K) :
    ∃ tr : Transcendental ℂ D.n,
      let L := Divisor.poles hF (Units.mk0 D.n tr.ne_zero)
      Divisor.degree L=4+(d 1:ℤ) ∧ 12≤Divisor.degree L+(L.support.card:ℤ) ∧ 5≤L.support.card := by
  obtain ⟨_,_,e,_,_⟩ := curveQuadraticParameter D rank d mixed two small
  obtain ⟨tr,degree,lower⟩ := curveQuadraticRamification D rank d mixed two small hF
  have upper := curveRationalRamificationBudget hF e D.n tr
  refine ⟨tr,degree,?_⟩
  omega

end
end SquareFreeQuintic
