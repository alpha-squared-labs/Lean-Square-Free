/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticBlocks
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! The genus-zero ramification budget from the Wronskian of a rational pencil. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti TauCeti.AlgebraicGeometry
noncomputable section

private theorem wronskianRoot (p q : ℂ[X]) (x : ℂ) (live : wronskian p q≠0) :
    p.rootMultiplicity x≤(wronskian p q).rootMultiplicity x+1 := by
  have dvd := p.pow_rootMultiplicity_dvd x
  have dp := pow_sub_one_dvd_derivative_of_pow_dvd dvd
  have small := (pow_dvd_pow (X-C x) (Nat.sub_le (p.rootMultiplicity x) 1)).trans dvd
  have div : (X-C x)^(p.rootMultiplicity x-1)∣wronskian p q :=
    dvd_sub (dvd_mul_of_dvd_left small _) (dvd_mul_of_dvd_left dp _)
  have le := (le_rootMultiplicity_iff live).mpr div
  omega

private theorem localWronskian (P : Place ℂ (RatFunc ℂ)) (p q : ℂ[X]) (hp : p≠0) (hq : q≠0)
    (w : wronskian p q≠0) (h : ℕ) (bound : q.natDegree≤h) :
    let φ := algebraMap ℂ[X] (RatFunc ℂ)
    P.ord (φ p/φ q)-1≤P.ord (φ (wronskian p q))+(2*(h:ℤ)-2)*(WeilDivisor.ofPoint (Place.infty ℂ)).coeff P := by
  intro φ
  rw [P.ord_div (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc ℂ)) with rfl | ⟨x,rfl⟩
  · have deg := natDegree_wronskian_lt_add w
    simp only [φ,Place.ord_infty,RatFunc.intDegree_polynomial,WeilDivisor.coeff_ofPoint_self,mul_one]
    omega
  · have root (r : ℂ[X]) (nz : r≠0) : (Place.adicOfIrreducible (irreducible_X_sub_C x)).ord (φ r)=(r.rootMultiplicity x:ℤ) := by
      rw [Place.ord_adicOfIrreducible_algebraMap,rootMultiplicity_eq_multiplicity,ite_eq_right nz]
    rw [root _ hp,root _ hq,root _ w,WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _),mul_zero,add_zero]
    have le := wronskianRoot p q x w
    omega

private theorem pencilWronskian (x : RatFunc ℂ) (tr : Transcendental ℂ x) :
    wronskian x.num x.denom≠0 := by
  intro zero
  obtain ⟨a,b⟩ := x.isCoprime_num_denom.wronskian_eq_zero_iff.mp zero
  have eqn := x.num_div_denom
  rw [eq_C_of_derivative_eq_zero a,eq_C_of_derivative_eq_zero b,RatFunc.algebraMap_C,RatFunc.algebraMap_C,←map_div₀] at eqn
  exact tr (eqn ▸ isAlgebraic_algebraMap _)

private theorem pencilAtPlace {K : Type} [Field K] [Algebra ℂ K] [Algebra (RatFunc ℂ) K]
    [IsScalarTower ℂ (RatFunc ℂ) K] [FiniteDimensional (RatFunc ℂ) K]
    (e : RatFunc ℂ ≃ₐ[ℂ] K) (x : RatFunc ℂ) (tr : Transcendental ℂ x)
    (hx : e x=algebraMap (RatFunc ℂ) K RatFunc.X) (P : Place ℂ (RatFunc ℂ)) :
    let E := Place.equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c)
    let φ := algebraMap ℂ[X] (RatFunc ℂ)
    let W := wronskian x.num x.denom
    ∃ p q : ℂ[X],p≠0 ∧ q≠0 ∧ q.natDegree≤ max x.num.natDegree x.denom.natDegree ∧
      (wronskian p q=W ∨ wronskian p q= -W) ∧
      P.ord (φ p/φ q)=(Place.ramificationIdx (RatFunc ℂ) (E P):ℤ) := by
  intro E φ W
  let R := RatFunc ℂ
  let Q := (E P).restrict ℂ R
  let m := (Place.ramificationIdx R (E P):ℤ)
  have transport (y : R) : (E P).ord (e y)=P.ord y := by
    exact (Place.ord_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) P (e y)).trans (congrArg P.ord (e.symm_apply_apply y))
  have restrict (v y : R) (hy : e y=algebraMap R K v) : P.ord y=m*Q.ord v := by
    rw [←transport,hy,Place.ord_algebraMap_restrict ℂ R (E P)]
  have num : x.num≠0 := RatFunc.num_ne_zero tr.ne_zero
  have den := x.denom_ne_zero
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
    (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc ℂ)) with inf | ⟨c,fin⟩
  · refine ⟨x.denom,x.num,den,num,le_max_left ..,Or.inr (wronskian_neg_eq _ _).symm,?_⟩
    have hy : e x⁻¹=algebraMap R K RatFunc.X⁻¹ := by rw [map_inv₀,hx,map_inv₀]
    have h := restrict _ _ hy
    rw [inf,Place.ord_infty_inv_X,mul_one] at h
    rwa [←x.num_div_denom,inv_div] at h
  · let p := x.num-C c*x.denom
    have ratio : φ p/φ x.denom=x-RatFunc.C c := by
      simp only [p,map_sub,map_mul,φ,RatFunc.algebraMap_C,sub_div,x.num_div_denom,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero den)]
    have pn : p≠0 := by
      intro z
      rw [z,map_zero,zero_div] at ratio
      exact tr (sub_eq_zero.mp ratio.symm ▸ isAlgebraic_algebraMap c)
    have wr : wronskian p x.denom=W := by
      simp only [p,W,wronskian,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
      ring
    refine ⟨p,x.denom,pn,den,le_max_right ..,Or.inl wr,?_⟩
    have hy : e (x-RatFunc.C c)=algebraMap R K (RatFunc.X-RatFunc.C c) := by
      rw [map_sub,map_sub,hx,←RatFunc.algebraMap_eq_C,e.commutes,IsScalarTower.algebraMap_apply ℂ R K]
    have h := restrict _ _ hy
    rw [fin,Place.ord_adicOfIrreducible_X_sub_C_self,mul_one] at h
    exact ratio ▸ h

/-- The Riemann–Hurwitz upper bound for a nonconstant function on a rational
complex curve. Finite places use the Wronskian multiplicity and the point
at infinity uses its degree bound. -/
theorem curveRationalRamificationBudget {K : Type} [Field K] [Algebra ℂ K] (hF : IsFunctionField ℂ K)
    (e : RatFunc ℂ ≃ₐ[ℂ] K) (n : K) (tr : Transcendental ℂ n) :
    letI := ratFuncAlgebraOfTranscendental tr
    letI := isScalarTower_ratFuncAlgebraOfTranscendental tr
    letI := isFunctionField_iff_functionField.mp hF
    Divisor.degree (Divisor.tameDifferent ℂ K (IsFunctionField.ratFunc ℂ))≤
      2*Divisor.degree (Divisor.poles hF (Units.mk0 n tr.ne_zero))-2 := by
  classical
  let _ := ratFuncAlgebraOfTranscendental tr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental tr
  let _ := isFunctionField_iff_functionField.mp hF
  let x := e.symm n
  let E := Place.equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c)
  let hR := IsFunctionField.ratFunc ℂ
  let φ := algebraMap ℂ[X] (RatFunc ℂ)
  let h := max x.num.natDegree x.denom.natDegree
  have tx : Transcendental ℂ x := fun alg => tr (by simpa [x] using alg.algHom e.toAlgHom)
  have hx : e x=algebraMap (RatFunc ℂ) K RatFunc.X := (e.apply_symm_apply n).trans (algebraMap_ratFuncAlgebraOfTranscendental_X tr).symm
  let W := wronskian x.num x.denom
  have nw := pencilWronskian x tx
  let Z := Divisor.principal hR (Units.mk0 (φ W) (RatFunc.algebraMap_ne_zero nw))+(2*(h:ℤ)-2) • WeilDivisor.ofPoint (Place.infty ℂ)
  have coeff (D : Divisor ℂ (RatFunc ℂ)) (P) : WeilDivisor.coeff (Finsupp.domCongr E D) (E P)=D.coeff P := by
    simp only [WeilDivisor.coeff,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  have le : Divisor.tameDifferent ℂ K hR≤Finsupp.domCongr E Z := by
    apply WeilDivisor.le_iff.mpr
    intro Q
    obtain ⟨P,rfl⟩ := E.surjective Q
    obtain ⟨p,q,np,nq,bound,sign,order⟩ := pencilAtPlace e x tx hx P
    have live : wronskian p q≠0 := sign.elim (fun eqn => eqn ▸ nw) (fun eqn => eqn ▸ neg_ne_zero.mpr nw)
    have ord : P.ord (φ (wronskian p q))=P.ord (φ W) := sign.elim (fun eqn => by rw [eqn])
      (fun eqn => by rw [eqn,map_neg,P.ord_neg])
    have estimate := localWronskian P p q np nq live h bound
    rw [Divisor.coeff_tameDifferent,coeff,WeilDivisor.coeff_add,Divisor.coeff_principal,WeilDivisor.coeff_zsmul]
    change _≤P.ord (φ W)+_
    dsimp only at estimate order
    rw [order,ord] at estimate
    exact estimate
  have poles : Divisor.poles hF (Units.mk0 n tr.ne_zero)=Finsupp.domCongr E (Divisor.poles hR (Units.mk0 x tx.ne_zero)) := by
    ext Q
    obtain ⟨P,rfl⟩ := E.surjective Q
    rw [coeff,Divisor.coeff_poles,Divisor.coeff_poles,Units.val_mk0,Units.val_mk0]
    exact congrArg (fun k : ℤ => max (-k) 0) (Place.ord_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) P n)
  have degree := Divisor.degree_le_of_le le
  rw [Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) Z] at degree
  rw [poles,Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) _,
    Divisor.degree_poles_eq_max_natDegree]
  simpa [Z,h,hR,Divisor.degree_principal,Divisor.degree_ofPoint,Place.degree_infty] using degree

end
end SquareFreeQuintic
