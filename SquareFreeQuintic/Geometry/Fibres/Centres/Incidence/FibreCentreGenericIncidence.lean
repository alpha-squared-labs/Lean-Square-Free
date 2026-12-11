/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import SquareFreeQuintic.Geometry.Fibres.Centres.Incidence.FibreCentreIncidencePrime
import Mathlib.Tactic

/-! Testing the projective incidence prime at the actual projected generic point. -/

@[expose] public section
namespace SquareFreeQuintic
open MvPolynomial
noncomputable section
local notation "A₅" => MvPolynomial (Fin 5) ℂ
local notation "Pl" => MvPolynomial FibreCentrePluckerIndex ℂ

private theorem scaledValue {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (F : A₅) (t : K) :
    (aeval (R := K) (fun j => Polynomial.C (x j)*Polynomial.X) (map (algebraMap ℂ K) F)).eval t =
      aeval (t • x) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p j ih =>
    simp only [map_mul,map_X,aeval_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,ih,
      Pi.smul_apply,smul_eq_mul,mul_comm t]

private theorem coneCriterion {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (F : A₅) :
    F∈fibreCentreSurfaceIdeal x ↔ ∀ t : K, aeval (t • x) F=0 := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  change aeval (R := K) (fun j => Polynomial.C (x j)*Polynomial.X) (map (algebraMap ℂ K) F)=0 ↔ _
  constructor
  · intro h t
    rw [←scaledValue,h,Polynomial.eval_zero]
  · intro all
    exact Polynomial.funext fun t => (scaledValue x F t).trans ((all t).trans Polynomial.eval_zero.symm)

private theorem pointDirectionValue {K : Type} [Field K] [Algebra ℂ K] (x u : Fin 5 → K) (P : Pl) :
    eval u (map (aeval x).toRingHom (fibreCentrePointDirection P)) = aeval (fibreCentreMinors x u) P := by
  unfold fibreCentrePointDirection
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p s ih =>
    simp only [map_mul,map_sub,eval₂Hom_X',map_C,map_X,eval_C,eval_X,aeval_X,ih,fibreCentreMinors]
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]

/-- A Plücker polynomial belongs to the global prime for x precisely when
it vanishes on the minors of x and every direction over the same field.
Arbitrary scaling of x is absorbed by scaling the direction. -/
theorem fibreCentreGenericIncidenceIff {K : Type} [Field K] [Algebra ℂ K] (x : Fin 5 → K) (P : Pl) :
    P∈fibreCentreIncidenceIdeal (fibreCentreSurfaceIdeal x) ↔
      ∀ u : Fin 5 → K, aeval (fibreCentreMinors x u) P=0 := by
  let _ : Infinite K := Infinite.of_injective (algebraMap ℂ K) (algebraMap ℂ K).injective
  let Q := fibreCentrePointDirection P
  let I := fibreCentreSurfaceIdeal x
  have criterion : P∈fibreCentreIncidenceIdeal I ↔ ∀ d, Q.coeff d∈I := by
    change map (Ideal.Quotient.mk I) Q=0 ↔ _
    simp only [MvPolynomial.ext_iff,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [criterion]
  constructor
  · intro co u
    have eqn : map (aeval x).toRingHom Q=0 := by
      ext d
      rw [coeff_map]
      change aeval x (Q.coeff d)=0
      simpa only [one_smul] using (coneCriterion x _).mp (co d) 1
    exact (pointDirectionValue x u P).symm.trans (by rw [show fibreCentrePointDirection P=Q from rfl,eqn,map_zero])
  · intro van d
    apply (coneCriterion x _).mpr
    intro t
    have mul (u : Fin 5 → K) : fibreCentreMinors (t • x) u = fibreCentreMinors x (t • u) := by
      funext s
      simp only [fibreCentreMinors,Pi.smul_apply,smul_eq_mul]
      ring
    have eqn : map (aeval (t • x)).toRingHom Q=0 := by
      apply MvPolynomial.funext
      intro u
      rw [map_zero]
      exact (pointDirectionValue (t • x) u P).trans (mul u ▸ van (t • u))
    change (aeval (t • x)).toRingHom (Q.coeff d)=0
    simpa only [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using
      congrArg (fun f : MvPolynomial (Fin 5) K => f.coeff d) eqn

end
end SquareFreeQuintic
