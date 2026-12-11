/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Curves.QuadraticProjections.CurveQuadraticParameter
public import SquareFreeQuintic.Geometry.Curves.Parametrization.CurveRationalBlock
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import all SquareFreeQuintic.Geometry.Curves.Hilbert.CurveCoordinateDegree

/-! Primitive parameter blocks and their exact degrees on the original conic. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti TauCeti.AlgebraicGeometry
noncomputable section

private theorem primitiveOrder (p : Fin 5 → ℂ[X]) (h : ℕ)
    (bound : ∀ i,(p i).natDegree≤h) (full : ∃ i,(p i).natDegree=h ∧ p i≠0)
    (free : ∀ x : ℂ,∃ i,(p i).eval x≠0) (P : Place ℂ (RatFunc ℂ)) :
    let Z := h • WeilDivisor.ofPoint (Place.infty ℂ)
    (∀ i,-Z.coeff P≤P.ord (algebraMap ℂ[X] (RatFunc ℂ) (p i))) ∧
      ∃ i,-Z.coeff P=P.ord (algebraMap ℂ[X] (RatFunc ℂ) (p i)) := by
  intro Z
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q,hq,rfl⟩
  · obtain ⟨j,hj,_⟩ := full
    simp only [Z,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_self,mul_one,
      Place.ord_infty,RatFunc.intDegree_polynomial]
    exact ⟨fun i => neg_le_neg (by exact_mod_cast bound i),j,by rw [hj]⟩
  · obtain ⟨x,root⟩ := IsAlgClosed.exists_root q (ne_of_gt (degree_pos_of_irreducible hq))
    obtain ⟨j,hj⟩ := free x
    have nd : ¬q ∣ p j := fun dvd => hj (root.dvd dvd)
    simp only [Z,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_of_ne
      (Place.adicOfIrreducible_ne_infty hq),mul_zero,neg_zero,Place.ord_adicOfIrreducible_algebraMap]
    exact ⟨fun i => by positivity,j,by rw [multiplicity_eq_zero_of_not_dvd nd]; rfl⟩

/-- The coordinate pole divisor in the rational parameter is the degree at
infinity plus the principal divisor of the common scale. -/
theorem curvePrimitiveBlockDivisor {K : Type*} [Field K] [Algebra ℂ K]
    (hF : IsFunctionField ℂ K) (e : RatFunc ℂ ≃ₐ[ℂ] K) (v : Fin 5 → Kˣ)
    (p : Fin 5 → ℂ[X]) (h : ℕ) (g : (RatFunc ℂ)ˣ)
    (scale : ∀ i,algebraMap ℂ[X] (RatFunc ℂ) (p i)=(g:RatFunc ℂ)*e.symm (v i:K))
    (bound : ∀ i,(p i).natDegree≤h) (full : ∃ i,(p i).natDegree=h ∧ p i≠0)
    (free : ∀ x : ℂ,∃ i,(p i).eval x≠0) :
    coordinatePoleDivisor hF v=Finsupp.domCongr
      (Place.equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c))
      (h • WeilDivisor.ofPoint (Place.infty ℂ)+Divisor.principal (IsFunctionField.ratFunc ℂ) g) := by
  classical
  let E := Place.equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c)
  let Z := h • WeilDivisor.ofPoint (Place.infty ℂ)
  let G := Divisor.principal (IsFunctionField.ratFunc ℂ) g
  change coordinatePoleDivisor hF v=Finsupp.domCongr E (Z+G)
  refine WeilDivisor.ext fun Q => ?_
  obtain ⟨P,rfl⟩ := E.surjective Q
  have row (i) : P.ord (algebraMap ℂ[X] (RatFunc ℂ) (p i))=G.coeff P+(E P).ord (v i:K) := by
    rw [scale,P.ord_mul g.ne_zero ((map_ne_zero e.symm).mpr (v i).ne_zero),Divisor.coeff_principal]
    exact congrArg (P.ord (g:RatFunc ℂ)+ ·) (Place.ord_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) P (v i:K)).symm
  obtain ⟨lower,j,hit⟩ := primitiveOrder p h bound full free P
  obtain ⟨i,hi⟩ := coordinateMinimum hF v (E P)
  have lo := lower i
  have le := WeilDivisor.le_iff.mp (coordinateEffective hF v j) (E P)
  rw [WeilDivisor.coeff_zero,WeilDivisor.coeff_add,Divisor.coeff_principal] at le
  change -Z.coeff P≤_ at lo
  change -Z.coeff P=_ at hit
  rw [row] at lo hit
  simp only [WeilDivisor.coeff,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  change (coordinatePoleDivisor hF v).coeff (E P)=(Z+G).coeff P
  rw [WeilDivisor.coeff_add]
  omega

/-- In any rational parameter, the largest degree of a primitive polynomial block
is the degree of the coordinate pole divisor on the original function field. -/
theorem curvePrimitiveBlockDegree {K : Type*} [Field K] [Algebra ℂ K]
    (hF : IsFunctionField ℂ K) (e : RatFunc ℂ ≃ₐ[ℂ] K) (v : Fin 5 → Kˣ)
    (p : Fin 5 → ℂ[X]) (h : ℕ) (g : (RatFunc ℂ)ˣ)
    (scale : ∀ i,algebraMap ℂ[X] (RatFunc ℂ) (p i)=(g:RatFunc ℂ)*e.symm (v i:K))
    (bound : ∀ i,(p i).natDegree≤h) (full : ∃ i,(p i).natDegree=h ∧ p i≠0)
    (free : ∀ x : ℂ,∃ i,(p i).eval x≠0) :
    Divisor.degree (coordinatePoleDivisor hF v)=(h:ℤ) := by
  have eqn := curvePrimitiveBlockDivisor hF e v p h g scale bound full free
  rw [eqn,Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl ℂ) e.toRingEquiv (fun c => e.commutes c) _]
  rw [map_add,map_nsmul,Divisor.degree_ofPoint,
    Place.degree_infty,Divisor.degree_principal]
  simp

/-- A block of the conic parametrization, including its common scale in the
function field and the absence of base points on the whole projective line. -/
def CurvePrimitiveBlock {K : Type*} [Field K] [Algebra ℂ K] (e : RatFunc ℂ ≃ₐ[ℂ] K)
    (v : Fin 5 → K) (h : ℕ) (p : Fin 5 → ℂ[X]) : Prop :=
  (∃ g : (RatFunc ℂ)ˣ,∀ i,algebraMap ℂ[X] (RatFunc ℂ) (p i)=(g:RatFunc ℂ)*e.symm (v i)) ∧
  (∀ i,(p i).natDegree≤h) ∧ (∃ i,(p i).natDegree=h ∧ p i≠0) ∧
  (∀ i,((p i).homogenize h).IsHomogeneous h) ∧
  (∀ z : Fin 2 → ℂ,z≠0 → ∃ i,MvPolynomial.eval z ((p i).homogenize h)≠0)

/-- Both blocks of the actual branch have primitive binary forms in the same
rational parameter, of the two stated degrees. -/
theorem curveQuadraticBlocks {K : Type} [Field K] [Algebra ℂ K] (D : Branch K)
    (rank : Algebra.trdeg ℂ K=1) (d : ℕ → ℕ) (mixed : MixedDegrees D 1 d)
    (two : d 0=2) (small : d 1≤3) :
    ∃ (e : RatFunc ℂ ≃ₐ[ℂ] K) (A B : Fin 5 → ℂ[X]),
      e RatFunc.X∈Submodule.span ℂ (Set.range D.a) ∧
      CurvePrimitiveBlock e D.a 2 A ∧ CurvePrimitiveBlock e D.b (d 1) B := by
  obtain ⟨_,t,e,mem,ht⟩ := curveQuadraticParameter D rank d mixed two small
  obtain ⟨hF,da,db⟩ := curveBlockPoleDegrees D rank d mixed
  have block (v : Fin 5 → K) (nz : ∀ i,v i≠0) (n : ℕ)
      (deg : Divisor.degree (coordinatePoleDivisor hF (fun i => Units.mk0 (v i) (nz i)))=(n:ℤ)) :
      ∃ p,CurvePrimitiveBlock e v n p := by
    obtain ⟨p,h,g,ng,rep,bound,full,hom,free⟩ := curveRationalBlock (fun i => e.symm (v i))
      ⟨0,(map_ne_zero e.symm).mpr (nz 0)⟩
    have affine (x : ℂ) : ∃ i,(p i).eval x≠0 := by
      obtain ⟨i,hit⟩ := free ![x,1] (fun zero => one_ne_zero (congrFun zero 1))
      change MvPolynomial.aeval (![x,1] : Fin 2 → ℂ) ((p i).homogenize h)≠0 at hit
      rw [aeval_homogenize_of_eq_one (bound i) _ rfl] at hit
      exact ⟨i,hit⟩
    have eqn := curvePrimitiveBlockDegree hF e (fun i => Units.mk0 (v i) (nz i)) p h
      (Units.mk0 g ng) rep bound full affine
    have same : h=n := by exact_mod_cast eqn.symm.trans deg
    subst n
    exact ⟨p,⟨Units.mk0 g ng,rep⟩,bound,full,hom,free⟩
  obtain ⟨A,ha⟩ := block D.a _ 2 (by simpa only [two] using da)
  obtain ⟨B,hb⟩ := block D.b _ _ db
  exact ⟨e,A,B,ht ▸ mem,ha,hb⟩

end
end SquareFreeQuintic
