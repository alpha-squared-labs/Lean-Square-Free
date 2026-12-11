/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! The degree-three fibre acquires a double line from the
order at infinity in the complementary rational chart. -/

@[expose] public section
namespace SquareFreeQuintic
open Polynomial TauCeti
noncomputable section

/-- Transport the rational place at infinity to the other chart. A drop of
two degrees produces a double root over the shared field, even if the
chosen numerator and denominator have common factors at finite places. -/
theorem cubicFibreDoubleRoot {E : Type*} [Field E] (e : RatFunc E ≃ₐ[E] RatFunc E)
    (p q p' q' : E[X]) (pd : p.natDegree=3) (qd : q.natDegree=3)
    (pd' : p'.natDegree≤1) (pn' : p'≠0) (qd' : q'.natDegree=3)
    (same : algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q =
      e (algebraMap E[X] (RatFunc E) p' / algebraMap E[X] (RatFunc E) q')) :
    ∃ z : E, (X-C z)^2 ∣ p := by
  classical
  let f := algebraMap E[X] (RatFunc E)
  have commutes : ∀ c : E,e.toRingEquiv (algebraMap E (RatFunc E) c)=
      algebraMap E (RatFunc E) ((RingEquiv.refl E) c) := fun c => e.commutes c
  let P := Place.equivOfRingEquiv (RingEquiv.refl E) e.toRingEquiv commutes (Place.infty E)
  have degree : P.degree=1 := by
    dsimp only [P]
    rw [Place.degree_equivOfRingEquiv,Place.degree_infty]
  have pn : p≠0 := ne_zero_of_natDegree_gt (show 0<p.natDegree by omega)
  have qn : q≠0 := ne_zero_of_natDegree_gt (show 0<q.natDegree by omega)
  have qn' : q'≠0 := ne_zero_of_natDegree_gt (show 0<q'.natDegree by omega)
  have order : 2≤P.ord (f p/f q) := by
    have same' : f p/f q = e.toRingEquiv (f p'/f q') := same
    rw [same']
    dsimp only [P]
    rw [Place.ord_equivOfRingEquiv,RingEquiv.symm_apply_apply]
    rw [(Place.infty E).ord_div (RatFunc.algebraMap_ne_zero pn') (RatFunc.algebraMap_ne_zero qn')]
    simp only [Place.ord_infty,RatFunc.intDegree_polynomial]
    omega
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C degree with inf | ⟨z,fin⟩
  · rw [inf,(Place.infty E).ord_div (RatFunc.algebraMap_ne_zero pn) (RatFunc.algebraMap_ne_zero qn)] at order
    simp [Place.ord_infty,pd,qd] at order
  · have localOrder (r : E[X]) (rn : r≠0) :
        (Place.adicOfIrreducible (irreducible_X_sub_C z)).ord (f r)=(r.rootMultiplicity z:ℤ) := by
      rw [Place.ord_adicOfIrreducible_algebraMap,rootMultiplicity_eq_multiplicity,ite_eq_right rn]
    rw [fin,(Place.adicOfIrreducible _).ord_div (RatFunc.algebraMap_ne_zero pn) (RatFunc.algebraMap_ne_zero qn),
      localOrder p pn,localOrder q qn] at order
    exact ⟨z,(le_rootMultiplicity_iff pn).mp (by omega)⟩

/-- A ternary linear form with the indicated coefficients. -/
def cubicLinearForm (L : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, MvPolynomial.C (L i)*MvPolynomial.X i

private theorem linearFormRepresentation {L : MvPolynomial (Fin 3) ℂ}
    (h : L.IsHomogeneous 1) : L=cubicLinearForm (fun i => L.coeff (Finsupp.single i 1)) := by
  simpa only [ite_true,cubicLinearForm,Algebra.smul_def,MvPolynomial.algebraMap_eq] using
    (MvPolynomial.homogeneousComponent_of_mem h).symm.trans (MvPolynomial.homogeneousComponent_one_eq_sum L)

private theorem positiveTotalDegree (p : ℂ[X][X]) (hp : 0<p.natDegree) :
    0<(Bivariate.equivMvPolynomial ℂ p).totalDegree := by
  by_contra! h
  have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have val := congrArg (Bivariate.equivMvPolynomial ℂ).symm eq
  simp only [AlgEquiv.symm_apply_apply,Bivariate.equivMvPolynomial_symm_C] at val
  have d := congrArg natDegree val
  simp at d
  omega

/-- A double root over the rational function field of the shared direction
descends to a homogeneous double line. The nonzero coefficient of the
cube of the other coordinate gives a constant leading coefficient. -/
theorem cubicFibreDoubleLine (G : MvPolynomial (Fin 3) ℂ) (hom : G.IsHomogeneous 3)
    (lead : G.coeff (Finsupp.single 2 3) ≠ 0)
    (z : RatFunc ℂ)
    (root : (X-C z)^2 ∣ Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ))
      ((Bivariate.equivMvPolynomial ℂ).symm (dehomogenize 0 G))) :
    ∃ L M : Fin 3 → ℂ, G=(cubicLinearForm L)^2*cubicLinearForm M := by
  let F := dehomogenize 0 G
  let f := (Bivariate.equivMvPolynomial ℂ).symm F
  let φ := algebraMap ℂ[X] (RatFunc ℂ)
  let a := G.coeff (Finsupp.single 2 3)
  have small : F.totalDegree≤3 := (totalDegree_dehomogenize_le _ G).trans hom.totalDegree_le
  have top : F.coeff (Finsupp.single 1 3)=a := by
    have eq := coeff_dehomogenize_single hom (0:Fin 3) (1:Fin 2)
    simpa [F,a] using eq
  have fc : f.coeff 3=C a := (Bivariate.coeff_equivMvPolynomial_symm_of_totalDegree_le small).trans (congrArg C top)
  have fd : f.natDegree=3 := natDegree_eq_of_le_of_coeff_ne_zero
    (Bivariate.natDegree_equivMvPolynomial_symm_le small) (by rw [fc]; exact C_ne_zero.mpr lead)
  have fl : f.leadingCoeff=C a := by rw [leadingCoeff,fd,fc]
  have value : aeval z f=0 := by
    rw [aeval_def,eval₂_eq_eval_map]
    obtain ⟨g,hg⟩ := root
    change f.map φ=(X-C z)^2*g at hg
    rw [hg,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide : 2≠0),zero_mul]
  have mon : (C (C a⁻¹)*f).Monic := by
    rw [Monic,leadingCoeff_mul,leadingCoeff_C,fl,←map_mul,inv_mul_cancel₀ lead,map_one]
  have iz : IsIntegral ℂ[X] z := ⟨_,mon,by change aeval z (C (C a⁻¹)*f)=0; rw [map_mul,value,mul_zero]⟩
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp iz
  have hr' : φ r=z := hr
  let l : ℂ[X][X] := X-C r
  have divides : l^2 ∣ f := (map_dvd_map φ (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) ((monic_X_sub_C r).pow 2)).mp (by
    simpa only [l,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hr'] using root)
  obtain ⟨m,hm⟩ := divides
  have ln : l≠0 := X_sub_C_ne_zero _
  have mn : m≠0 := fun h => (ne_zero_of_natDegree_gt (by omega : 0<f.natDegree)) (by rw [hm,h,mul_zero])
  have md : m.natDegree=1 := by
    rw [hm,natDegree_mul (pow_ne_zero _ ln) mn,natDegree_pow,show l.natDegree=1 from natDegree_X_sub_C r] at fd
    omega
  let eqv := Bivariate.equivMvPolynomial ℂ
  have part : F=(eqv l)^2*eqv m := by
    have h := congrArg eqv hm
    simpa only [eqv,f,AlgEquiv.apply_symm_apply,map_mul,map_pow] using h
  have dL : 0<(eqv l).totalDegree := positiveTotalDegree l (by simp [l])
  have dM : 0<(eqv m).totalDegree := positiveTotalDegree m (by omega)
  have ln' : eqv l≠0 := fun h => ln (eqv.injective (by simpa using h))
  have dn : (eqv l)^2≠0 := pow_ne_zero _ ln' 
  have en : eqv m≠0 := fun h => mn (eqv.injective (by simpa using h))
  rw [part,MvPolynomial.totalDegree_mul_of_isDomain dn en,pow_two,
    MvPolynomial.totalDegree_mul_of_isDomain ln' ln'] at small
  obtain ⟨L,hL,vL⟩ := exists_isHomogeneous_dehomogenize_eq (0:Fin 3)
    (p := eqv l) (N := 1) (by omega)
  obtain ⟨M,hM,vM⟩ := exists_isHomogeneous_dehomogenize_eq (0:Fin 3)
    (p := eqv m) (N := 1) (by omega)
  have lift : G=L^2*M := by
    apply dehomogenize_injOn (0:Fin 3) 3 hom ((hL.pow 2).mul hM)
    rw [map_mul,map_pow,vL,vM]
    exact part
  exact ⟨fun i => L.coeff (Finsupp.single i 1),fun i => M.coeff (Finsupp.single i 1),
    by rw [lift,←linearFormRepresentation hL,←linearFormRepresentation hM]⟩

end
end SquareFreeQuintic
