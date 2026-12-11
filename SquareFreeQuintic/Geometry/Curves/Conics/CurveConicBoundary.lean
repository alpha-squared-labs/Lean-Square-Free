/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.Conics.CurveConicSeries
public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticRamification
public import SquareFreeQuintic.Geometry.Curves.Poles.CurveInfinityExistence

/-! Distinct geometric poles specialize to distinct actual left directions. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti TauCeti.AlgebraicGeometry Finset
noncomputable section

/-- A finite pole has equal values for all five product coordinates. Indeed the
time times the difference of two products is polynomial and hence regular. -/
private theorem equalAtPole {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (e : RatFunc ℂ ≃ₐ[ℂ] K) (p q : Fin 5 → ℂ[X]) (b : ℕ) (tr : Transcendental ℂ D.n)
    (left : CurvePrimitiveBlock e D.a 2 p) (right : CurvePrimitiveBlock e D.b b q)
    (x : ℂ) (pole : (Place.adicOfIrreducible (irreducible_X_sub_C x)).ord (e.symm D.n)<0) :
    ∀ i,(p i).eval x^2*(q i).eval x=(p 0).eval x^2*(q 0).eval x := by
  let H (i : Fin 5) := (p i)^2*q i
  let φ := algebraMap ℂ[X] (RatFunc ℂ)
  obtain ⟨u,hu⟩ := left.1
  obtain ⟨v,hv⟩ := right.1
  have gen (i : Fin 5) : e (φ (H i))=(e u)^2*(e v)*(D.a i^2*D.b i) := by
    simp only [H,map_mul,map_pow,φ,hu,hv,AlgEquiv.apply_symm_apply]; ring
  have const (a : ℂ) : e (φ (C a))=algebraMap ℂ K a := by
    exact (congrArg e (RatFunc.algebraMap_C a)).trans (e.commutes a)
  intro i
  let Δ := H i-H 0
  let R := C (D.θ 0)*H i-C (D.θ i)*H 0
  have identity : e.symm D.n*φ Δ=φ R := by
    apply e.injective
    simp only [Δ,R,map_mul,map_sub,AlgEquiv.apply_symm_apply,gen,const,D.normalized,one_pow,mul_one]
    linear_combination (e u)^2*(e v)*D.incidence i
  by_contra ne
  have nd : ¬ X-C x ∣ Δ := by simpa only [dvd_iff_isRoot,IsRoot,Δ,H,eval_sub,eval_mul,eval_pow,sub_eq_zero] using ne
  have dn : Δ≠0 := fun h => nd (by rw [h]; exact dvd_zero _)
  have nonzero : φ Δ≠0 := fun bad => dn (RatFunc.algebraMap_injective ℂ (bad.trans (map_zero φ).symm))
  let P := Place.adicOfIrreducible (irreducible_X_sub_C x)
  have order := congrArg P.ord identity
  rw [P.ord_mul ((map_ne_zero e.symm).mpr tr.ne_zero) nonzero] at order
  simp only [φ,P,Place.ord_adicOfIrreducible_algebraMap,multiplicity_eq_zero_of_not_dvd nd,Nat.cast_zero,add_zero] at order
  omega

/-- Two finite parameter values over infinity give actual points of the branch
with projectively distinct left coordinates. -/
theorem curveConicDistinctBoundary {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d) (two : d 0=2) (small : d 1≤3) :
    ∃ x y x' y' : Fin 5 → ℂ,onBranch D x y ∧ onBranch D x' y' ∧
      (∀ i,x i^2*y i=x 0^2*y 0) ∧ (∀ i,x' i^2*y' i=x' 0^2*y' 0) ∧ ∀ c : ℂ,x≠c • x' := by
  classical
  obtain ⟨e,p,q,_,left,right⟩ := curveQuadraticBlocks D rank d mixed two small
  obtain ⟨hF,_,_⟩ := curveBlockPoleDegrees D rank d mixed
  obtain ⟨tr,_,_,card⟩ := curveQuadraticGeometricPoles D rank d mixed two small hF
  let L := Divisor.poles hF (Units.mk0 D.n tr.ne_zero)
  let E := Place.equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c)
  let S := L.support.erase (E (Place.infty ℂ))
  have big : 1<S.card := by
    have h := pred_card_le_card_erase (s := L.support) (a := E (Place.infty ℂ))
    change 5≤L.support.card at card
    change 1<(L.support.erase (E (Place.infty ℂ))).card
    omega
  have finitePole (P : Place ℂ K) (hP : P∈S) : ∃ x : ℂ,P=E (Place.adicOfIrreducible (irreducible_X_sub_C x)) ∧
      (Place.adicOfIrreducible (irreducible_X_sub_C x)).ord (e.symm D.n)<0 := by
    obtain ⟨fin,mem⟩ := mem_erase.mp hP
    have degree := (E.symm P).degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc ℂ)
    obtain inf | ⟨x,atX⟩ := Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C degree
    · exact (fin (by rw [←inf,E.apply_symm_apply])).elim
    have eqn : P=E (Place.adicOfIrreducible (irreducible_X_sub_C x)) := by rw [←atX,E.apply_symm_apply]
    refine ⟨x,eqn,?_⟩
    have neg := (Divisor.mem_support_poles_iff hF).mp mem
    rw [eqn] at neg
    exact lt_of_eq_of_lt (Place.ord_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv
      (fun c => e.commutes c) (Place.adicOfIrreducible (irreducible_X_sub_C x)) D.n).symm neg
  obtain ⟨P,hP,Q,hQ,pq⟩ := one_lt_card.mp big
  obtain ⟨x,ex,px⟩ := finitePole P hP
  obtain ⟨y,ey,py⟩ := finitePole Q hQ
  have xy : x≠y := fun h => pq (by rw [ex,ey,h])
  obtain ⟨l,_,la⟩ := curvePrimitiveGeneric e _ _ _ left
  obtain ⟨r,_,rb⟩ := curvePrimitiveGeneric e _ _ _ right
  have point (w : ℂ) : onBranch D (fun i => (p i).eval w) (fun i => (q i).eval w) := by
    have free (f : Fin 5 → ℂ[X]) (h : ℕ) (bounds : ∀ i,(f i).natDegree≤h)
        (nz : ∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z ((f i).homogenize h)≠0) :
        ∃ i,(f i).eval w≠0 := by
      obtain ⟨i,hi⟩ := nz ![w,1] (fun dead => one_ne_zero (congrFun dead 1))
      refine ⟨i,?_⟩
      change MvPolynomial.aeval (![w,1] : Fin 2 → ℂ) ((f i).homogenize h)≠0 at hi
      rw [aeval_homogenize_of_eq_one (bounds i) _ rfl] at hi
      exact hi
    exact curvePolynomialSpecialization D _ (fun alg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp alg))
      p q l r la rb w (free p _ left.2.1 left.2.2.2.2) (free q _ right.2.1 right.2.2.2.2)
  refine ⟨_,_,_,_,point x,point y,equalAtPole D e p q _ tr left right x px,equalAtPole D e p q _ tr left right y py,?_⟩
  obtain ⟨U,_,basis,_⟩ := curveConicCoordinateRows p (curveConicCompleteSeries D rank d mixed two small e p left)
  intro c prop
  have moment (j : Fin 3) (a : ℂ) : ∑ i,U (j.castLE (by decide : 3≤5)) i*(p i).eval a=a^j.val := by
    simpa [eval_finsetSum,Algebra.smul_def] using congrArg (Polynomial.eval a) (basis j)
  have same (j : Fin 3) : x^j.val=c*y^j.val := by
    rw [←moment j x,←moment j y,Finset.mul_sum]
    apply sum_congr rfl; intro i _
    rw [show (p i).eval x=c*(p i).eval y from congrFun prop i]; ring
  have unit : 1=c := by simpa using same 0
  exact xy (by simpa [←unit] using same 1)

end
end SquareFreeQuintic
