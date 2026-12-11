/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticBasePoints
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! Exact fibres and degree of the time function on the quadratic endpoint. -/

@[expose] public section
namespace SquareFreeQuintic
open TauCeti TauCeti.AlgebraicGeometry
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The homogeneous incidence product as a section on the normalization. -/
def curveProductZeros (D : Branch K) (hF : IsFunctionField ℂ K) (i : Fin 5) : Divisor ℂ K :=
  (2:ℕ) • curveSectionZeros hF (fun j => Units.mk0 (D.a j) (D.unitCoords j).1) i+
    curveSectionZeros hF (fun j => Units.mk0 (D.b j) (D.unitCoords j).2) i

private theorem fibreShift (D : Branch K) (hF : IsFunctionField ℂ K) (P : Place ℂ K) :
    ∃ c : ℤ,∀ i,(curveProductZeros D hF i).coeff P=P.ord (D.n-algebraMap ℂ K (D.θ i))+c := by
  let a (j) := Units.mk0 (D.a j) (D.unitCoords j).1
  let b (j) := Units.mk0 (D.b j) (D.unitCoords j).2
  refine ⟨2*(coordinatePoleDivisor hF a).coeff P+(coordinatePoleDivisor hF b).coeff P-
    P.ord (D.n-algebraMap ℂ K (D.θ 0)),fun i => ?_⟩
  rw [←D.incidence i,P.ord_mul (mul_ne_zero (curveTimeAvoidsRoots D 0) (pow_ne_zero _ (D.unitCoords i).1)) (D.unitCoords i).2,
    P.ord_mul (curveTimeAvoidsRoots D 0) (pow_ne_zero _ (D.unitCoords i).1),P.ord_pow]
  change ((2:ℕ) • curveSectionZeros hF a i+curveSectionZeros hF b i).coeff P=_
  simp only [curveSectionZeros,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,Divisor.coeff_principal,Units.val_mk0,a,b]
  push_cast; ring

private theorem productDegree (D : Branch K) (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (two : d 0=2) (hF : IsFunctionField ℂ K) (i : Fin 5) :
    Divisor.degree (curveProductZeros D hF i)=4+(d 1:ℤ) := by
  obtain ⟨_,da,db⟩ := curveBlockPoleDegrees D rank d mixed
  simp only [curveProductZeros,curveSectionZeros,map_add,map_nsmul,Divisor.degree_principal,zero_add]
  rw [da,db,two]; norm_num

private theorem productUnit (D : Branch K) (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (two : d 0=2) (small : d 1≤3)
    (hF : IsFunctionField ℂ K) (P : Place ℂ K) : ∃ i,(curveProductZeros D hF i).coeff P=0 := by
  obtain ⟨i,hi,hj⟩ := curveQuadraticProductFree D rank d mixed two small hF P
  exact ⟨i,by simp only [curveProductZeros,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,hi,hj,mul_zero,add_zero]⟩

/-- The input varies on the conic. Its fibre above each conjugate root is the
full product divisor, with the stated multiplicities. Its pole degree is 4+d_b. -/
theorem curveQuadraticTimeFibres (D : Branch K) (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ)
    (mixed : MixedDegrees D 1 d) (two : d 0=2) (small : d 1≤3) (hF : IsFunctionField ℂ K) :
    ∃ tr : Transcendental ℂ D.n,
      let u := Units.mk0 D.n tr.ne_zero
      Divisor.degree (Divisor.poles hF u)=4+(d 1:ℤ) ∧
      ∀ i,curveProductZeros D hF i=Divisor.principal hF (Units.mk0 _ (curveTimeAvoidsRoots D i))+Divisor.poles hF u := by
  have tr : Transcendental ℂ D.n := by
    intro alg
    have dead : curveProductZeros D hF 0=0 := by
      ext P
      obtain ⟨c,eqn⟩ := fibreShift D hF P
      have ord (i) := P.ord_eq_zero_of_isAlgebraic (alg.sub (isAlgebraic_algebraMap (D.θ i)))
      obtain ⟨j,hj⟩ := productUnit D rank d mixed two small hF P
      rw [eqn j,ord,zero_add] at hj
      rw [eqn,ord,hj,WeilDivisor.coeff_zero,add_zero]
    have deg := productDegree D rank d mixed two hF 0
    rw [dead,map_zero] at deg
    omega
  let u := Units.mk0 D.n tr.ne_zero
  let f (i) := D.n-algebraMap ℂ K (D.θ i)
  have fibres (i) : curveProductZeros D hF i=Divisor.principal hF (Units.mk0 _ (curveTimeAvoidsRoots D i))+Divisor.poles hF u := by
    ext P
    obtain ⟨c,eqn⟩ := fibreShift D hF P
    obtain ⟨j,hj⟩ := productUnit D rank d mixed two small hF P
    rw [eqn] at hj
    have eff (k) : 0≤(curveProductZeros D hF k).coeff P :=
      WeilDivisor.coeff_nonneg (add_nonneg (nsmul_nonneg (coordinateEffective hF _ k) _) (coordinateEffective hF _ k)) P
    have least (k) : P.ord (f j)≤P.ord (f k) := by
      have h := eff k
      rw [eqn] at h
      dsimp only [f]; omega
    have lower := P.min_ord_le_ord_add (show D.n + -(algebraMap ℂ K (D.θ j))≠0 from by simpa only [sub_eq_add_neg] using curveTimeAvoidsRoots D j)
    rw [P.ord_neg,P.ord_algebraMap,←sub_eq_add_neg] at lower
    have nn : min (P.ord (f 0)) (P.ord (f 1))≤0 := by
      have diff : f 0 + -(f 1)=algebraMap ℂ K (D.θ 1-D.θ 0) := by simp only [f,map_sub]; ring
      have live := (map_ne_zero (algebraMap ℂ K)).mpr (sub_ne_zero.mpr (D.distinct.ne (by decide : (1:Fin 5)≠0)))
      have b := P.min_ord_le_ord_add (diff ▸ live : f 0 + -(f 1)≠0)
      rwa [P.ord_neg,diff,P.ord_algebraMap] at b
    have nonpos := (le_min (least 0) (least 1)).trans nn
    have plus : f j+algebraMap ℂ K (D.θ j)=D.n := sub_add_cancel _ _
    have upper := P.min_ord_le_ord_add (plus ▸ tr.ne_zero : f j+algebraMap ℂ K (D.θ j)≠0)
    rw [plus,P.ord_algebraMap,min_eq_left nonpos] at upper
    rw [eqn,WeilDivisor.coeff_add,Divisor.coeff_principal,Divisor.coeff_poles]
    change P.ord (f i)+c=P.ord (f i)+max (-P.ord D.n) 0
    change P.ord (f j)+c=0 at hj
    change min (P.ord D.n) 0≤P.ord (f j) at lower
    omega
  refine ⟨tr,?_,fibres⟩
  have deg := productDegree D rank d mixed two hF 0
  rwa [fibres,map_add,Divisor.degree_principal,zero_add] at deg

end
end SquareFreeQuintic
